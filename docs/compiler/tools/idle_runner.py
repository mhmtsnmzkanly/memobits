"""Require a quiet Linux runner before recording a timing sample."""

from pathlib import Path
import time


def counters():
    with Path("/proc/stat").open() as stats:
        fields = stats.readline().split()
    # user, nice, system, idle, iowait, irq, softirq, steal. Guest time is
    # included in user and nice. Count iowait and steal as unavailable.
    ticks = [int(field) for field in fields[1:9]]
    return sum(ticks), ticks[3]


def main():
    previous = counters()
    consecutive = 0
    for _ in range(60):
        time.sleep(1)
        current = counters()
        total = current[0] - previous[0]
        idle = (current[1] - previous[1]) / total if total > 0 else 0.0
        print(f"CPU idle {idle:.1%}", flush=True)
        previous = current
        consecutive = consecutive + 1 if idle >= 0.95 else 0
        if consecutive == 5:
            return
    raise SystemExit("runner busy, discard this run")


if __name__ == "__main__":
    main()
