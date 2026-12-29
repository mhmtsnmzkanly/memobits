#!/usr/bin/env python3
"""Write a local, operator-controlled policy for the catalog."""
import argparse
import json
import secrets
import hashlib
import re
from pathlib import Path

STATEMENTS = {
    1: ("write", "CREATE TABLE IF NOT EXISTS events (id INTEGER PRIMARY KEY, title TEXT NOT NULL, category TEXT NOT NULL, date TEXT NOT NULL, description TEXT NOT NULL)"),
    2: ("write", """INSERT OR IGNORE INTO events VALUES
        (1,'Riverfront Makers Market','Market','2027-05-08','Meet independent makers, ceramicists and print artists along the river.'),
        (2,'Night Garden Sessions','Music','2027-05-14','An intimate evening of acoustic music in the botanical garden.'),
        (3,'Color in Motion','Workshop','2027-05-22','Explore layered color and movement in a hands-on painting session.'),
        (4,'Sunday Book Exchange','Market','2027-06-06','Bring a book and discover a new favorite at the reading room.')"""),
    3: ("read", """SELECT 0,?1,?2,'','' UNION ALL
        SELECT id,title,category,date,description FROM
        (SELECT id,title,category,date,substr(description,1,120) AS description FROM events
        WHERE (?1 = '' OR instr(lower(title || ' ' || description),lower(?1)) > 0)
        AND (?2 = '' OR category = ?2) ORDER BY date,id LIMIT 10)"""),
    4: ("read", "SELECT id,title,category,date,description FROM events WHERE id = ?1"),
    5: ("write", "UPDATE events SET title=?1,category=?2,date=?3,description=?4 WHERE id=?5"),
}


def policy(path, port, shutdown_key):
    if not re.fullmatch(r"[0-9a-f]{64}", shutdown_key):
        raise ValueError("shutdown key must be 64 lowercase hex characters")
    statements = dict(STATEMENTS)
    csrf = hashlib.sha256(("csrf:" + shutdown_key).encode()).hexdigest()
    statements[4] = ("read", f"""SELECT 0,'{csrf}','Market','',''
        UNION ALL SELECT id,title,category,date,description FROM events WHERE id=?1""")
    statements[5] = ("write", f"""UPDATE events SET title=?1,category=?2,date=?3,description=?4
        WHERE id=?5 AND ?6='{csrf}'""")
    statements[6] = ("read", f"SELECT 1,'shutdown','Market','2027-01-01','authorized' WHERE ?1 = '{shutdown_key}'")
    return {
        "grants": ["native-network", "storage", "timer"],
        "nativeNetwork": {"routes": {"1": {"address": f"127.0.0.1:{port}", "operations": ["http-listen"]}}},
        "storage": {"path": str(Path(path).resolve()), "namespace": "catalog", "keys": [1],
                    "statements": {str(k): {"mode": m, "sql": s} for k, (m, s) in statements.items()}},
        "stopOnResult": 99,
        "idleMs": 300000,
        "limits": {"turns": 1000000},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--database", required=True)
    parser.add_argument("--port", type=int, default=18081)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    if not 1 <= args.port <= 65535:
        parser.error("port must be between 1 and 65535")
    key = secrets.token_hex(32)
    output = Path(args.output)
    with output.open("x") as f:
        output.chmod(0o600)
        json.dump(policy(args.database, args.port, key), f, indent=2)
        f.write("\n")
    print("Shutdown key:", key)
