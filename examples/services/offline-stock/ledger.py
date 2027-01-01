"""Offline Depot administration for trusted local SQLite databases."""
import argparse
from contextlib import closing
import os
from pathlib import Path
import sqlite3
import tempfile

INDEXES = {
    "depot_balance": "CREATE INDEX depot_balance ON movements(product, delta)",
    "depot_orders": "CREATE INDEX depot_orders ON movements(kind, id DESC)",
}


def connect(path, mode="ro"):
    return sqlite3.connect(path.resolve().as_uri() + "?mode=" + mode, uri=True, timeout=5)


def validate(db):
    version = db.execute("PRAGMA user_version").fetchone()[0]
    if version not in (0, 1):
        raise ValueError("Unknown schema version")
    if db.execute("PRAGMA integrity_check").fetchall() != [("ok",)] or db.execute(
            "PRAGMA foreign_key_check").fetchone():
        raise ValueError("Inconsistent SQLite database")
    # Only the original service DDL and reviewed index migration are supported.
    tables = dict(db.execute("SELECT name,sql FROM sqlite_master WHERE type='table'"))
    expected = {
        "products": "CREATE TABLE products (id INTEGER PRIMARY KEY, name TEXT NOT NULL)",
        "movements": """CREATE TABLE movements (
            id INTEGER PRIMARY KEY, reference TEXT NOT NULL UNIQUE,
            product INTEGER NOT NULL REFERENCES products(id), delta INTEGER NOT NULL,
            kind TEXT NOT NULL CHECK(kind IN ('order','adjustment')))""",
    }
    if any(tables.get(k, "").split() != ddl.split() for k, ddl in expected.items()):
        raise ValueError("Unexpected Depot table shape")
    if db.execute("SELECT name FROM sqlite_master WHERE type='trigger'").fetchone():
        raise ValueError("Unexpected trigger")
    if db.execute("SELECT id FROM products ORDER BY id").fetchall() != [(1,), (2,), (3,)]:
        raise ValueError("Expected three products")
    if db.execute("SELECT count(*) FROM movements WHERE reference IN "
                  "('opening-1','opening-2','opening-3')").fetchone() != (3,):
        raise ValueError("Missing opening balances")
    if version == 1:
        indexes = dict(db.execute("SELECT name,sql FROM sqlite_master WHERE type='index'"))
        if any(indexes.get(name) != sql for name, sql in INDEXES.items()):
            raise ValueError("Unexpected Depot indexes")
    return version


def publish(source, destination):
    # Hard-link publication requires a private local directory on one filesystem.
    for suffix in ("", "-wal", "-shm", "-journal"):
        if os.path.lexists(str(destination) + suffix):
            raise FileExistsError(destination)
    with tempfile.TemporaryDirectory(dir=destination.parent) as temp:
        staged = Path(temp) / "snapshot"
        with closing(connect(source)) as original, closing(sqlite3.connect(staged)) as copy:
            original.backup(copy)
            copy.execute("PRAGMA journal_mode=DELETE")
            validate(copy)
        staged.chmod(0o600)
        os.link(staged, destination)


def migrate(path, rollback):
    with closing(connect(path, "rw")) as db:
        db.execute("BEGIN IMMEDIATE")
        try:
            if validate(db) == 1:
                db.rollback()
                return False
            # The reserved writer lock prevents changes between snapshot and DDL.
            publish(path, rollback)
            for statement in INDEXES.values():
                db.execute(statement)
            db.execute("PRAGMA user_version=1")
            validate(db)
            db.commit()
            return True
        except BaseException:
            db.rollback()
            raise


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["backup", "restore", "migrate"])
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path, help="fresh path, rollback snapshot for migrate")
    args = parser.parse_args()
    if args.action == "migrate":
        print("Migrated" if migrate(args.source, args.destination) else "Already at version 1")
    else:
        publish(args.source, args.destination)
        print("Verified snapshot written")
