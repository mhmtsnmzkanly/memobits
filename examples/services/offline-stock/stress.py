"""Run in a private fixture. No user paths accepted."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
import json
from pathlib import Path
import sqlite3
import tempfile
import time

import ledger
from serve import service, client


def check(condition):
    if not condition:
        raise AssertionError("Unexpected ledger result")


def fixture(work, count, seconds):
    database = work / "active.sqlite"
    with service(work, database):
        pass
    with closing(ledger.connect(database, "rw")) as db:
        with db:
            db.executemany("INSERT INTO movements(reference,product,delta,kind) VALUES(?,1,?,'adjustment')",
                           ((f"h-{i}", 1 if i % 2 else -1) for i in range(count)))
    backup = work / "v0.sqlite"
    restored = work / "copy.sqlite"
    # A name collision on the second index must roll back the first.
    ledger.publish(database, restored)
    with closing(ledger.connect(restored, "rw")) as db:
        db.execute("CREATE INDEX depot_orders ON movements(kind)")
    try:
        ledger.migrate(restored, work / "undo.sqlite")
        raise AssertionError("Migration did not fail")
    except sqlite3.OperationalError:
        with closing(ledger.connect(restored)) as db:
            check(ledger.validate(db) == 0)
            check(not db.execute("SELECT name FROM sqlite_master WHERE name='depot_balance'").fetchall())
    check(ledger.migrate(database, backup))
    check(not ledger.migrate(database, backup))
    try:
        ledger.publish(database, backup)
        raise AssertionError("Overwrote snapshot")
    except FileExistsError:
        pass
    invalid = work / "unknown.sqlite"
    ledger.publish(database, invalid)
    with closing(ledger.connect(invalid, "rw")) as db:
        db.execute("PRAGMA user_version=99")
    bad_output = work / "bad-output.sqlite"
    try:
        ledger.publish(invalid, bad_output)
        raise AssertionError("Published unsupported schema")
    except ValueError:
        check(not bad_output.exists())
    for path in [backup, database]:
        with closing(ledger.connect(path)) as db:
            stmt = "SELECT sum(delta) FROM movements WHERE product=3"
            print("plan", ledger.validate(db), db.execute("EXPLAIN QUERY PLAN " + stmt).fetchall())
            start = time.monotonic()
            for _ in range(50):
                check(db.execute(stmt).fetchone() == (20,))
            print("50 sparse balance reads ms", round(1000*(time.monotonic()-start), 2), flush=True)
    with service(work, database) as (port, proc):
        def place(i):
            return client.request(port, "POST", "/orders",
                                  {"product":3, "amount":14, "reference":f"race-{i}"})[0]
        with ThreadPoolExecutor(max_workers=6) as pool:
            check(sorted(pool.map(place, range(6))) == [200] + [409]*5)
        def read():
            status, payload = client.request(port, "GET", "/products")
            check(status == 200 and [r[2] for r in json.loads(payload)["rows"]] == [100,50,6])
        start = time.monotonic()
        reads = 0
        while True:
            read()
            reads += 1
            if reads % 30 == 1:
                rss = Path(f"/proc/{proc.pid}/status")
                if rss.exists():
                    print(reads, next(x for x in rss.read_text().splitlines() if x.startswith("VmRSS:")), flush=True)
            if time.monotonic() - start >= seconds:
                break
            time.sleep(1)
        print("Verified reads", reads)
    ledger.publish(database, work / "v1.sqlite")
    for name, version, balance in [("v0", 0, 20), ("v1", 1, 6)]:
        target = work / (name + "-restore.sqlite")
        ledger.publish(work / (name + ".sqlite"), target)
        with closing(ledger.connect(target)) as db:
            check(ledger.validate(db) == version)
            check(db.execute("SELECT sum(delta) FROM movements WHERE product=3").fetchone() == (balance,))
        with service(work, target) as (port, _):
            check(json.loads(client.request(port,"GET","/products")[1])["rows"][2][2] == balance)
    print("Rollback, migration, contention and both restores passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--rows", default=100000, type=int)
    parser.add_argument("--seconds", default=0, type=int)
    args = parser.parse_args()
    if not 0 <= args.rows <= 1000000 or args.rows % 2 or not 0 <= args.seconds <= 86400:
        parser.error("Choose an even row count up to one million and a duration within one day")
    with tempfile.TemporaryDirectory() as tmp:
        fixture(Path(tmp), args.rows, args.seconds)
