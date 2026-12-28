//! Policy-scoped persistent SQLite key/value storage.
use super::Event;
use rusqlite::{params, Connection, OptionalExtension};
use serde_json::Value;
use std::{collections::HashSet, sync::mpsc::SyncSender};
pub(super) struct Storage {
    db: Option<Connection>,
    keys: HashSet<i32>,
    namespace: String,
    statements: Value,
    streams: bool,
}
impl Storage {
    pub(super) fn new(policy: &Value) -> Result<Self, String> {
        let enabled = policy["grants"]
            .as_array()
            .is_some_and(|a| a.iter().any(|v| v == "storage"));
        let mut out = Self {
            db: None,
            keys: HashSet::new(),
            namespace: String::new(),
            statements: policy["storage"]["statements"].clone(),
            streams: policy["grants"]
                .as_array()
                .is_some_and(|a| a.iter().any(|v| v == "streams")),
        };
        if !enabled {
            return Ok(out);
        }
        let s = &policy["storage"];
        out.namespace = s["namespace"]
            .as_str()
            .filter(|s| !s.is_empty() && s.len() <= 128)
            .ok_or("storage namespace required")?
            .into();
        for key in s["keys"].as_array().ok_or("storage keys required")? {
            let k = key
                .as_i64()
                .filter(|k| *k >= 0 && *k <= i32::MAX as i64)
                .ok_or("invalid storage key")?;
            out.keys.insert(k as i32);
        }
        let max_bytes = match s.get("maxBytes") {
            None => 64 * 1048576,
            Some(value) => value.as_u64().ok_or("invalid storage maxBytes")?,
        };
        if !(1048576..=1073741824).contains(&max_bytes) {
            return Err("storage maxBytes must be 1 MiB through 1 GiB".into());
        }
        if !out.statements.is_null() && !out.statements.is_object() {
            return Err("storage statements must be an object".into());
        }
        if let Some(statements) = out.statements.as_object() {
            for (id, definition) in statements {
                if id
                    .parse::<i32>()
                    .ok()
                    .filter(|n| *n > 0 && n.to_string() == *id)
                    .is_none()
                {
                    return Err("statement IDs must be positive integers".into());
                }
                let sql = definition["sql"].as_str().ok_or("statement SQL required")?;
                if sql.len() > 65536 {
                    return Err("statement SQL exceeds limit".into());
                }
                let mode = definition["mode"]
                    .as_str()
                    .ok_or("statement mode required")?;
                if !matches!(mode, "read" | "write") {
                    return Err("statement mode must be read or write".into());
                }
            }
        }
        let path = s["path"]
            .as_str()
            .ok_or("native storage requires explicit path")?;
        let db = Connection::open(path).map_err(|e| e.to_string())?;
        db.busy_timeout(std::time::Duration::from_millis(100))
            .map_err(|e| e.to_string())?;
        let page_size: u64 = db
            .query_row("PRAGMA page_size", [], |r| r.get(0))
            .map_err(|e| e.to_string())?;
        let pages = max_bytes / page_size;
        let actual: u64 = db
            .query_row(&format!("PRAGMA max_page_count={pages}"), [], |r| r.get(0))
            .map_err(|e| e.to_string())?;
        if actual > pages {
            return Err("existing database exceeds storage quota".into());
        }
        db.execute_batch(
            "PRAGMA trusted_schema=OFF;
             BEGIN;
             CREATE TABLE IF NOT EXISTS mb_values(
               namespace TEXT NOT NULL, key INTEGER NOT NULL, value BLOB NOT NULL,
               PRIMARY KEY(namespace,key));
             CREATE TABLE IF NOT EXISTS mb_chunks(
               namespace TEXT NOT NULL, key INTEGER NOT NULL, chunk INTEGER NOT NULL,
               value BLOB NOT NULL, PRIMARY KEY(namespace,key,chunk));
             COMMIT;",
        )
        .map_err(|e| e.to_string())?;
        // SQLite counts the namespace, key and record header in its row limit.
        // Keep the wire value ceiling independent of that storage overhead.
        db.set_limit(rusqlite::limits::Limit::SQLITE_LIMIT_LENGTH, 1048576 + 256);
        db.set_limit(rusqlite::limits::Limit::SQLITE_LIMIT_SQL_LENGTH, 65536);
        db.set_limit(rusqlite::limits::Limit::SQLITE_LIMIT_VARIABLE_NUMBER, 128);
        out.db = Some(db);
        Ok(out)
    }
    pub(super) fn dispatch(
        &mut self,
        op: i32,
        args: [i32; 6],
        data: Vec<u8>,
        binary: bool,
        _tx: &SyncSender<Event>,
    ) -> Result<Option<Event>, i32> {
        if matches!(op, 125..=127) && !self.streams {
            return Err(1);
        }
        let [id, key, mode, _, _, _] = args;
        if id <= 0 {
            return Err(2);
        }
        let db = self.db.as_mut().ok_or(1)?;
        if !matches!(op,110..=114 | 125..=127 | 1300) {
            return Err(1);
        }
        if op != 113 && op != 114 && op != 1300 && !self.keys.contains(&key) {
            return Err(1);
        }
        if data.len() > 1048576 {
            return Err(4);
        }
        let deadline = std::time::Instant::now() + std::time::Duration::from_millis(100);
        db.progress_handler(1000, Some(move || std::time::Instant::now() >= deadline));
        let mut event = Event {
            kind: 2,
            id,
            status: 0,
            x: 0,
            y: 0,
            data: Vec::new(),
            binary: false,
        };
        let result: Result<(), i32> = (|| {
            match op {
                110 => {
                    if mode != 0 && mode != 1 {
                        return Err(2);
                    }
                    let value: Option<Vec<u8>> = db
                        .query_row(
                            "SELECT value FROM mb_values WHERE namespace=?1 AND key=?2",
                            params![self.namespace, key],
                            |r| r.get(0),
                        )
                        .optional()
                        .map_err(|_| 3)?;
                    event.data = value.ok_or(5)?;
                    if event.data.len() > 1048576 {
                        return Err(4);
                    }
                    event.binary = mode == 1;
                    if mode == 0 && std::str::from_utf8(&event.data).is_err() {
                        return Err(3);
                    }
                }
                111 => {
                    if !matches!(mode, 0 | 1) || (!data.is_empty() && binary != (mode == 1)) {
                        return Err(2);
                    }
                    db.execute("INSERT INTO mb_values VALUES(?1,?2,?3) ON CONFLICT(namespace,key) DO UPDATE SET value=excluded.value",params![self.namespace,key,data]).map_err(|_|3)?;
                }
                112 => {
                    db.execute(
                        "DELETE FROM mb_values WHERE namespace=?1 AND key=?2",
                        params![self.namespace, key],
                    )
                    .map_err(|_| 3)?;
                }
                113 => {
                    let mut stmt = db
                        .prepare("SELECT key FROM mb_values WHERE namespace=?1 ORDER BY key")
                        .map_err(|_| 3)?;
                    let rows = stmt
                        .query_map(params![self.namespace], |r| r.get::<_, i32>(0))
                        .map_err(|_| 3)?;
                    for row in rows {
                        let k = row.map_err(|_| 3)?;
                        if self.keys.contains(&k) {
                            event.data.extend(k.to_le_bytes());
                            event.x += 1;
                            if event.x > 4096 {
                                return Err(4);
                            }
                        }
                    }
                    event.binary = true;
                }
                114 => {
                    if !binary {
                        return Err(2);
                    }
                    let mut p = 0;
                    let mut records = Vec::new();
                    while p < data.len() {
                        if data.len() - p < 9 {
                            return Err(2);
                        }
                        let action = data[p];
                        let k = i32::from_le_bytes(data[p + 1..p + 5].try_into().unwrap());
                        let n = u32::from_le_bytes(data[p + 5..p + 9].try_into().unwrap()) as usize;
                        p += 9;
                        if !self.keys.contains(&k) {
                            return Err(1);
                        }
                        if action > 1 || (action == 0 && n != 0) || n > data.len() - p {
                            return Err(2);
                        }
                        records.push((action, k, &data[p..p + n]));
                        p += n;
                        if records.len() > 256 {
                            return Err(4);
                        }
                    }
                    if records.is_empty() {
                        return Err(2);
                    }
                    let tx = db.transaction().map_err(|_| 3)?;
                    for (action, k, value) in records {
                        if action == 0 {
                            tx.execute(
                                "DELETE FROM mb_values WHERE namespace=?1 AND key=?2",
                                params![self.namespace, k],
                            )
                            .map_err(|_| 3)?;
                        } else {
                            tx.execute("INSERT INTO mb_values VALUES(?1,?2,?3) ON CONFLICT(namespace,key) DO UPDATE SET value=excluded.value",params![self.namespace,k,value]).map_err(|_|3)?;
                        }
                    }
                    tx.commit().map_err(|_| 3)?;
                }
                125..=127 => {
                    if !binary && !data.is_empty() {
                        return Err(2);
                    }
                    if !(0..65536).contains(&mode) || data.len() > 65536 {
                        return Err(2);
                    }
                    match op {
                        125 => {
                            db.execute("INSERT INTO mb_chunks VALUES(?1,?2,?3,?4) ON CONFLICT(namespace,key,chunk) DO UPDATE SET value=excluded.value",params![self.namespace,key,mode,data]).map_err(|_|3)?;
                        }
                        126 => {
                            event.data = db
                                .query_row(
                                    // Do not materialize an existing oversized BLOB under
                                    // the runner's narrower SQLite length limit.
                                    "SELECT typeof(value), length(value),
                                            CASE WHEN typeof(value)='blob' AND length(value)<=65536
                                                 THEN value END
                                     FROM mb_chunks WHERE namespace=?1 AND key=?2 AND chunk=?3",
                                    params![self.namespace, key, mode],
                                    |row| {
                                        if row.get::<_, String>(0)? != "blob" {
                                            return Ok(Err(3));
                                        }
                                        if row.get::<_, i64>(1)? > 65536 {
                                            return Ok(Err(4));
                                        }
                                        Ok(Ok(row.get::<_, Vec<u8>>(2)?))
                                    },
                                )
                                .optional()
                                .map_err(|_| 3)?
                                .ok_or(5)??;
                            event.binary = true;
                        }
                        _ => {
                            if mode != 0 {
                                return Err(2);
                            }
                            db.execute(
                                "DELETE FROM mb_chunks WHERE namespace=?1 AND key=?2",
                                params![self.namespace, key],
                            )
                            .map_err(|_| 3)?;
                        }
                    }
                }
                1300 => {
                    let definition = &self.statements[key.to_string()];
                    let sql = definition["sql"].as_str().ok_or(1)?;
                    let mode = definition["mode"].as_str().ok_or(1)?;
                    let values: Vec<Value> = serde_json::from_slice(&data).map_err(|_| 2)?;
                    if values.len() > 128 {
                        return Err(4);
                    }
                    let mut bindings = Vec::new();
                    for value in values {
                        use rusqlite::types::Value as Sql;
                        bindings.push(match value {
                            Value::Null => Sql::Null,
                            Value::Bool(b) => Sql::Integer(i64::from(b)),
                            Value::Number(n) => {
                                if let Some(i) = n.as_i64() {
                                    Sql::Integer(i)
                                } else {
                                    Sql::Real(n.as_f64().ok_or(2)?)
                                }
                            }
                            Value::String(s) => Sql::Text(s),
                            _ => return Err(2),
                        });
                    }
                    let transaction = db.transaction().map_err(|_| 3)?;
                    {
                        let mut statement = transaction.prepare(sql).map_err(|_| 3)?;
                        if mode == "read" && !statement.readonly() {
                            return Err(1);
                        }
                        if statement.parameter_count() != bindings.len() {
                            return Err(2);
                        }
                        if mode == "write" {
                            event.x = i32::try_from(
                                statement
                                    .execute(rusqlite::params_from_iter(bindings.iter()))
                                    .map_err(|_| 3)?,
                            )
                            .map_err(|_| 4)?;
                        } else {
                            let count = statement.column_count();
                            if count > 128 {
                                return Err(4);
                            }
                            let columns: Vec<String> = statement
                                .column_names()
                                .iter()
                                .map(|s| s.to_string())
                                .collect();
                            let mut cursor = statement
                                .query(rusqlite::params_from_iter(bindings.iter()))
                                .map_err(|_| 3)?;
                            let mut rows = Vec::new();
                            let mut size = 0;
                            while let Some(row) = cursor.next().map_err(|_| 3)? {
                                if rows.len() >= 512 {
                                    return Err(4);
                                }
                                let mut cells = Vec::new();
                                for i in 0..count {
                                    use rusqlite::types::ValueRef;
                                    let cell = match row.get_ref(i).map_err(|_| 3)? {
                                        ValueRef::Null => Value::Null,
                                        ValueRef::Integer(n) => Value::from(n),
                                        ValueRef::Real(n) => Value::from(n),
                                        ValueRef::Text(v) => {
                                            Value::from(std::str::from_utf8(v).map_err(|_| 3)?)
                                        }
                                        ValueRef::Blob(v) => serde_json::json!({"bytes":v}),
                                    };
                                    size += serde_json::to_vec(&cell).map_err(|_| 3)?.len();
                                    if size > 1048576 {
                                        return Err(4);
                                    }
                                    cells.push(cell);
                                }
                                rows.push(cells);
                            }
                            event.x = rows.len() as i32;
                            event.data = serde_json::to_vec(
                                &serde_json::json!({"columns":columns,"rows":rows}),
                            )
                            .map_err(|_| 3)?;
                            if event.data.len() > 1048576 {
                                return Err(4);
                            }
                        }
                    }
                    transaction.commit().map_err(|_| 3)?;
                }
                _ => return Err(1),
            }
            Ok(())
        })();
        if let Err(status) = result {
            event.status = status;
            event.data.clear();
        }
        Ok(Some(event))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn policy(path: &std::path::Path) -> Value {
        serde_json::json!({"grants":["storage","streams"],"storage":{"namespace":"test","path":path,"keys":[1],"statements":{"1":{"sql":"CREATE TABLE IF NOT EXISTS items(id INTEGER PRIMARY KEY, name TEXT)","mode":"write"},"2":{"sql":"INSERT INTO items VALUES(?1,?2)","mode":"write"},"3":{"sql":"SELECT name FROM items WHERE id=?1","mode":"read"},"4":{"sql":"WITH RECURSIVE cnt(x) AS (VALUES(0) UNION ALL SELECT x+1 FROM cnt) SELECT sum(x) FROM cnt","mode":"read"}}}})
    }
    fn call(s: &mut Storage, op: i32, key: i32, mode: i32, data: &[u8]) -> Result<Event, i32> {
        let (tx, _) = std::sync::mpsc::sync_channel(1);
        s.dispatch(op, [1, key, mode, 0, 0, 0], data.to_vec(), true, &tx)
            .map(|e| e.unwrap())
    }
    #[test]
    fn invalid_policy_does_not_create_database() {
        let tmp = tempfile::tempdir().unwrap();
        let path = tmp.path().join("invalid.sqlite");
        for bad in [
            serde_json::json!(null),
            serde_json::json!("1048576"),
            serde_json::json!(-1),
            serde_json::json!(1.5),
        ] {
            let policy = serde_json::json!({"grants":["storage"],"storage":{"path":path,"namespace":"test","keys":[],"maxBytes":bad}});
            assert!(Storage::new(&policy).is_err());
            assert!(!path.exists());
        }
        let policy = serde_json::json!({"grants":["storage"],"storage":{"path":path,"namespace":"test","keys":[],"statements":{"01":{"sql":"SELECT 1","mode":"read"}}}});
        assert!(Storage::new(&policy).is_err());
        assert!(!path.exists());
    }

    #[test]
    fn wire_value_limit_excludes_sqlite_row_metadata() {
        let dir = tempfile::tempdir().unwrap();
        let mut s = Storage::new(&policy(&dir.path().join("quota.sqlite"))).unwrap();
        assert_eq!(call(&mut s, 111, 1, 0, b"binary").unwrap().status, 2);
        let payload = vec![255; 1048576];
        assert_eq!(call(&mut s, 111, 1, 1, &payload).unwrap().status, 0);
        assert_eq!(call(&mut s, 110, 1, 1, &[]).unwrap().data, payload);
        assert_eq!(call(&mut s, 110, 1, 0, &[]).unwrap().status, 3);
        assert_eq!(call(&mut s, 111, 1, 1, &vec![0; 1048577]).unwrap_err(), 4);
    }
    #[test]
    fn stored_chunk_read_bounds() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("chunks.sqlite");
        let mut p = policy(&path);
        drop(Storage::new(&p).unwrap());
        for index in [0, 65535] {
            for size in [0, 65535, 65536, 65537, 2 * 1024 * 1024] {
                // Simulate a pre-existing store without the runner connection limits.
                let mut db = Connection::open(&path).unwrap();
                let bytes = vec![42u8; size];
                db.execute(
                    "INSERT OR REPLACE INTO mb_chunks VALUES('test',1,?1,?2)",
                    params![index, bytes],
                )
                .unwrap();
                let tx = db.transaction().unwrap();
                tx.execute("DELETE FROM mb_chunks", []).unwrap();
                tx.rollback().unwrap();
                drop(db);

                let mut s = Storage::new(&p).unwrap();
                let event = call(&mut s, 126, 1, index, &[]).unwrap();
                if size > 65536 {
                    assert_eq!(event.status, 4);
                    assert!(event.data.is_empty());
                } else {
                    assert_eq!(event.status, 0);
                    assert!(event.binary);
                    assert_eq!(event.data, bytes);
                }
                assert_eq!(call(&mut s, 126, 2, index, &[]).err(), Some(1));
                let absent = call(&mut s, 126, 1, 1, &[]).unwrap();
                assert_eq!(absent.status, 5);
                assert!(absent.data.is_empty());
            }
        }
        let db = Connection::open(&path).unwrap();
        db.execute("INSERT INTO mb_chunks VALUES('test',1,1,'text')", [])
            .unwrap();
        drop(db);
        let mut s = Storage::new(&p).unwrap();
        let invalid = call(&mut s, 126, 1, 1, &[]).unwrap();
        assert_eq!(invalid.status, 3);
        assert!(invalid.data.is_empty());
        drop(s);

        p["grants"] = serde_json::json!(["storage"]);
        let mut s = Storage::new(&p).unwrap();
        assert_eq!(call(&mut s, 126, 1, 0, &[]).err(), Some(1));
    }

    #[test]
    fn persistent_kv_chunks_permissions_and_namespace() {
        let file = tempfile::NamedTempFile::new().unwrap();
        let p = policy(file.path());
        let mut s = Storage::new(&p).unwrap();
        assert_eq!(call(&mut s, 111, 1, 1, b"persist").unwrap().status, 0);
        assert_eq!(call(&mut s, 125, 1, 2, b"chunk").unwrap().status, 0);
        drop(s);
        let mut s = Storage::new(&p).unwrap();
        assert_eq!(call(&mut s, 110, 1, 1, &[]).unwrap().data, b"persist");
        assert_eq!(call(&mut s, 126, 1, 2, &[]).unwrap().data, b"chunk");
        assert_eq!(call(&mut s, 110, 2, 1, &[]).err(), Some(1));
        assert_eq!(call(&mut s, 127, 1, 0, &[]).unwrap().status, 0);
        assert_eq!(call(&mut s, 126, 1, 2, &[]).unwrap().status, 5);
        let mut p = p;
        p["storage"]["namespace"] = "other".into();
        let mut other = Storage::new(&p).unwrap();
        assert_eq!(call(&mut other, 110, 1, 1, &[]).unwrap().status, 5);
    }
    #[test]
    fn approved_sql_bindings_and_vm_deadline() {
        let file = tempfile::NamedTempFile::new().unwrap();
        let mut s = Storage::new(&policy(file.path())).unwrap();
        assert_eq!(call(&mut s, 1300, 1, 0, b"[]").unwrap().status, 0);
        assert_eq!(
            call(&mut s, 1300, 2, 0, br#"[1,"'; DROP TABLE items; --"]"#)
                .unwrap()
                .status,
            0
        );
        let selected = call(&mut s, 1300, 3, 0, b"[1]").unwrap();
        assert_eq!(selected.status, 0);
        assert_eq!(
            serde_json::from_slice::<Value>(&selected.data).unwrap()["rows"][0][0],
            "'; DROP TABLE items; --"
        );
        assert_eq!(call(&mut s, 1300, 99, 0, b"[]").unwrap().status, 1);
        assert_eq!(call(&mut s, 1300, 4, 0, b"[]").unwrap().status, 3);
    }
    #[test]
    fn invalid_batch_does_not_partially_commit() {
        let file = tempfile::NamedTempFile::new().unwrap();
        let mut s = Storage::new(&policy(file.path())).unwrap();
        let mut batch = vec![1];
        batch.extend(1i32.to_le_bytes());
        batch.extend(1u32.to_le_bytes());
        batch.push(42);
        batch.push(0);
        assert_eq!(call(&mut s, 114, 0, 0, &batch).unwrap().status, 2);
        assert_eq!(call(&mut s, 110, 1, 1, &[]).unwrap().status, 5);
    }
}
