#!/usr/bin/env python3
"""Generate the trusted board policy for one local server session."""
import argparse
import json
from pathlib import Path
import secrets


def policy(database, port):
    token = secrets.token_hex(32)
    statements = {
        1: ("write", "CREATE TABLE IF NOT EXISTS tasks(id INTEGER PRIMARY KEY, title TEXT NOT NULL, state TEXT NOT NULL, revision INTEGER NOT NULL DEFAULT 0)"),
        2: ("write", "INSERT OR IGNORE INTO tasks(id,title,state) VALUES (1,'Review release notes','Todo'),(2,'Verify browser build','Doing'),(3,'Prepare handoff','Todo')"),
        3: ("read", "SELECT id,title,state,revision FROM tasks ORDER BY id LIMIT 50"),
        4: ("read", f"SELECT '{token}' AS token"),
        5: ("write", f"UPDATE tasks SET state=CASE state WHEN 'Todo' THEN 'Doing' WHEN 'Doing' THEN 'Done' ELSE 'Todo' END, revision=revision+1 WHERE id=?1 AND ?2='{token}'"),
        6: ("read", f"SELECT 1 AS valid WHERE ?1='{token}'"),
    }
    return {
        "grants": ["native-network", "storage", "timer"],
        "nativeNetwork": {"routes": {"1": {"address": f"127.0.0.1:{port}", "operations": ["http-listen"]}}},
        "storage": {"path": str(Path(database).resolve()), "namespace": "board", "keys": [1],
                    "statements": {str(k): {"mode": mode, "sql": sql} for k, (mode, sql) in statements.items()}},
        "stopOnResult": 99, "idleMs": 300000, "limits": {"turns": 1000000},
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--database", required=True)
    p.add_argument("--port", type=int, default=18083)
    p.add_argument("--output", required=True)
    a = p.parse_args()
    if not 1 <= a.port <= 65535:
        p.error("invalid port")
    Path(a.output).write_text(json.dumps(policy(a.database, a.port), indent=2) + "\n")
