//! Policy-scoped persistent SQLite key/value storage.
use rusqlite::{params, Connection, OptionalExtension};
use serde_json::Value;
use std::{collections::HashSet, sync::mpsc::SyncSender};
use super::Event;
pub(super) struct Storage { db: Option<Connection>, keys: HashSet<i32>, namespace: String }
impl Storage {
    pub(super) fn new(policy: &Value) -> Result<Self,String> {
        let enabled = policy["grants"].as_array().is_some_and(|a| a.iter().any(|v| v == "storage"));
        let mut out = Self { db:None, keys:HashSet::new(), namespace:String::new() };
        if !enabled { return Ok(out); }
        let s = &policy["storage"];
        out.namespace = s["namespace"].as_str().filter(|s| !s.is_empty() && s.len() <= 128).ok_or("storage namespace required")?.into();
        for key in s["keys"].as_array().ok_or("storage keys required")? {
            let k = key.as_i64().filter(|k| *k >= 0 && *k <= i32::MAX as i64).ok_or("invalid storage key")?;
            out.keys.insert(k as i32);
        }
        let path = s["path"].as_str().ok_or("native storage requires explicit path")?;
        let db = Connection::open(path).map_err(|e|e.to_string())?;
        db.busy_timeout(std::time::Duration::from_millis(100)).map_err(|e|e.to_string())?;
        db.execute_batch("PRAGMA trusted_schema=OFF; CREATE TABLE IF NOT EXISTS mb_values(namespace TEXT NOT NULL,key INTEGER NOT NULL,value BLOB NOT NULL,PRIMARY KEY(namespace,key));").map_err(|e|e.to_string())?;
        out.db=Some(db); Ok(out)
    }
    pub(super) fn dispatch(&mut self,op:i32,args:[i32;6],data:Vec<u8>,_binary:bool,_tx:&SyncSender<Event>)->Result<Option<Event>,i32> {
        let [id,key,mode,_,_,_] = args;
        if id <= 0 { return Err(2); }
        let db=self.db.as_mut().ok_or(1)?;
        if !matches!(op,110..=114) {return Err(1);}
        if op != 113 && op != 114 && !self.keys.contains(&key) {return Err(1);}
        if data.len()>1048576 {return Err(4);}
        let mut event=Event{kind:2,id,status:0,x:0,y:0,data:Vec::new(),binary:false};
        let result:Result<(),i32>=(||{
            match op {
                110 => {
                    if mode != 0 && mode != 1 {return Err(2);}
                    let value:Option<Vec<u8>>=db.query_row("SELECT value FROM mb_values WHERE namespace=?1 AND key=?2",params![self.namespace,key],|r|r.get(0)).optional().map_err(|_|3)?;
                    event.data=value.ok_or(5)?; event.binary=mode==1;
                    if mode==0 && std::str::from_utf8(&event.data).is_err(){return Err(3);}
                },
                111 => {if mode!=0 && mode!=1{return Err(2);} db.execute("INSERT INTO mb_values VALUES(?1,?2,?3) ON CONFLICT(namespace,key) DO UPDATE SET value=excluded.value",params![self.namespace,key,data]).map_err(|_|3)?;},
                112 => {db.execute("DELETE FROM mb_values WHERE namespace=?1 AND key=?2",params![self.namespace,key]).map_err(|_|3)?;},
                113 => {
                    let mut stmt=db.prepare("SELECT key FROM mb_values WHERE namespace=?1 ORDER BY key").map_err(|_|3)?;
                    let rows=stmt.query_map(params![self.namespace],|r|r.get::<_,i32>(0)).map_err(|_|3)?;
                    for row in rows {let k=row.map_err(|_|3)?;if self.keys.contains(&k){event.data.extend(k.to_le_bytes());event.x+=1; if event.x>4096{return Err(4);}}} event.binary=true;
                },
                114 => {
                    let mut p=0;let mut records=Vec::new();
                    while p<data.len(){if data.len()-p<9{return Err(2);}let action=data[p];let k=i32::from_le_bytes(data[p+1..p+5].try_into().unwrap());let n=u32::from_le_bytes(data[p+5..p+9].try_into().unwrap()) as usize;p+=9;
                        if !self.keys.contains(&k){return Err(1);}if action>1 || (action==0 && n!=0) || n>data.len()-p{return Err(2);}records.push((action,k,&data[p..p+n]));p+=n;if records.len()>256{return Err(4);}}
                    if records.is_empty(){return Err(2);}let tx=db.transaction().map_err(|_|3)?;
                    for (action,k,value) in records {if action==0{tx.execute("DELETE FROM mb_values WHERE namespace=?1 AND key=?2",params![self.namespace,k]).map_err(|_|3)?;}else{tx.execute("INSERT INTO mb_values VALUES(?1,?2,?3) ON CONFLICT(namespace,key) DO UPDATE SET value=excluded.value",params![self.namespace,k,value]).map_err(|_|3)?;}}tx.commit().map_err(|_|3)?;
                },_=>return Err(1)
            } Ok(())
        })();
        if let Err(status)=result {event.status=status;event.data.clear();}
        Ok(Some(event))
    }
}
