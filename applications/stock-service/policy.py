#!/usr/bin/env python3
"""Generate a private policy with reviewed, parameterized SQL."""
import argparse
import json
from pathlib import Path

STATEMENTS = {
    1: ("write", "CREATE TABLE IF NOT EXISTS products (id INTEGER PRIMARY KEY, name TEXT NOT NULL)"),
    2: ("write", """CREATE TABLE IF NOT EXISTS movements (
        id INTEGER PRIMARY KEY, reference TEXT NOT NULL UNIQUE,
        product INTEGER NOT NULL REFERENCES products(id), delta INTEGER NOT NULL,
        kind TEXT NOT NULL CHECK(kind IN ('order','adjustment')))"""),
    3: ("write", "INSERT OR IGNORE INTO products VALUES (1,'Copper spool'),(2,'Steel bracket'),(3,'Optical sensor')"),
    4: ("read", """SELECT p.id,p.name,coalesce(sum(m.delta),0) AS stock
        FROM products p LEFT JOIN movements m ON m.product=p.id
        WHERE (?1='' OR instr(lower(p.name),lower(?1))>0)
        GROUP BY p.id ORDER BY p.id LIMIT ?2 OFFSET ?3"""),
    5: ("read", """SELECT id,reference,product,-delta AS quantity FROM movements
        WHERE kind='order' AND (?1=0 OR product=?1)
        ORDER BY id DESC LIMIT ?2 OFFSET ?3"""),
    # One guarded write transaction. A duplicate reference or insufficient stock
    # inserts no rows. SQLite serializes writers across processes as well.
    6: ("write", """INSERT OR IGNORE INTO movements(reference,product,delta,kind)
        SELECT ?1,p.id,?3,?4 FROM products p WHERE p.id=?2
        AND coalesce((SELECT sum(delta) FROM movements WHERE product=p.id),0)+?3
            BETWEEN 0 AND 1000000"""),
    8: ("write", """INSERT OR IGNORE INTO movements(reference,product,delta,kind)
        VALUES ('opening-1',1,100,'adjustment'),('opening-2',2,50,'adjustment'),('opening-3',3,20,'adjustment')"""),
    7: ("read", """SELECT p.id,coalesce(sum(m.delta),0) AS stock
        FROM products p LEFT JOIN movements m ON m.product=p.id
        WHERE p.id=?1 GROUP BY p.id"""),
}


def policy(path, port):
    return {
        "grants": ["native-network", "storage", "timer"],
        "nativeNetwork": {"routes": {"1": {"address": f"127.0.0.1:{port}", "operations": ["http-listen"]}}},
        "storage": {"path": str(Path(path).resolve()), "namespace": "stock", "keys": [1],
                    "statements": {str(k): {"mode": m, "sql": s} for k, (m, s) in STATEMENTS.items()}},
        "stopOnResult": 99, "idleMs": 300000, "limits": {"turns": 1000000},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--database", required=True)
    parser.add_argument("--port", type=int, default=18082)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    if not 1 <= args.port <= 65535:
        parser.error("port must be between 1 and 65535")
    Path(args.output).write_text(json.dumps(policy(args.database, args.port), indent=2) + "\n")
