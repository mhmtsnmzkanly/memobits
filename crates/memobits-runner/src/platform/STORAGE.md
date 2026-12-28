# Native SQLite storage protocol

The trusted policy must grant `storage` and supply `storage.path` (an explicit
SQLite file), `storage.namespace` and integer `storage.keys`. Values are isolated
by namespace and permitted key. The default database quota is 64 MiB;
`storage.maxBytes` can select 1 MiB through 1 GiB. The quota covers the database
file, not temporary filesystem journal overhead. Every command has a 100 ms
SQLite busy timeout and a 100 ms VM deadline checked every 1,000 instructions.

Operations 110–114 preserve the browser key/value protocol: get, put, delete,
list and atomic binary batch. Payloads are at most 1 MiB; batches have at most
256 records. Missing values return status 5. Denied keys return status 1.
Malformed batches are validated before a transaction changes the database.

The additional `streams` grant enables 125 put chunk,126 get chunk,127 delete
all chunks for a key. Arguments are `[requestId,key,chunkIndex,0,0,0]`; chunks
are at most 65,536 bytes and indices 0–65,535. Operation 127 requires chunkIndex 0.
Operation 126 returns status 5 for an absent chunk and status 4 for a stored
BLOB over 65,536 bytes, including values written by another connection above
the runner's SQLite length limit. The query checks the type and length before
returning the BLOB. A non-BLOB value returns status 3. All three failures have
empty payloads.
Chunk values use their own table and do not replace ordinary key/value values.

Native SQL opcode 1300 accepts `[requestId,statementId,0,0,0,0]` plus a JSON
array of bound parameters. Only statements predeclared by trusted policy can
execute; guest data is never SQL text. Example policy fragment:

```json
{"storage":{"path":"/tmp/example.sqlite","namespace":"example","keys":[1],"statements":{"1":{"sql":"CREATE TABLE IF NOT EXISTS items(id INTEGER PRIMARY KEY, name TEXT)","mode":"write"},"2":{"sql":"INSERT INTO items VALUES(?1,?2)","mode":"write"},"3":{"sql":"SELECT name FROM items WHERE id=?1","mode":"read"}}}}
```

Invoke statement 1 with `[]`, statement 2 with `[1,"hello"]`, and statement 3 with
`[1]`. Write completions put changed-row count in x. Read completions return
`{"columns":["name"],"rows":[["hello"]]}` and x=row count. Bindings support
null, boolean, integer, real and text. Returned BLOBs use `{"bytes":[...]}`.
At most 128 parameters,128 columns,512 rows and 1 MiB encoded result are allowed.
Read-mode statements must be SQLite-readonly. Every invocation runs in one
transaction; errors or result quota failures roll back. Approved statements
have database-wide authority and must be reviewed as trusted configuration;
they are not restricted to the key/value namespace.

Tests in `store.rs` cover reopen persistence, namespace/key denial, chunk
round trips/deletion, batch atomicity, SQL parameter injection resistance,
missing statement IDs, and interruption of a recursive query.
