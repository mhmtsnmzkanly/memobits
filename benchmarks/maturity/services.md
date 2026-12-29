# Native HTTP measurements

Run on Linux with the default-profile packaged compiler and runtime from the same build. From the repository root, using a fresh output file if preserving prior results.

```bash
python3 benchmarks/maturity/services.py --bin /path/to/package/default --output /tmp/services.json
```

The harness builds each guest once, then runs those same bytes with Wasmi and Wasmtime. Each run uses a private temporary SQLite database and policy, an ephemeral numeric loopback port, one warmup GET, and a protected shutdown. It checks status, a content marker, identical response bytes on every request, and matching response hashes across engines. No external traffic is generated. The temporary files are removed after the run. A port is selected by binding and releasing a socket, so a competing local process can win the bind race.

Each client sends 12 sequential requests over new connections. Client groups run in order at 1, 4 and 12 clients. This is a closed-loop test with no imposed arrival rate. Latencies include connection establishment and reading the complete body. Percentiles use nearest rank. Throughput includes thread-pool setup and teardown. Server CPU time is the change in user and system ticks in /proc, excluding client CPU. VmHWM is the process lifetime peak RSS through that group, including startup. CPU resolution is 10 ms on the recorded host. Very short runs are sensitive to scheduling and should be repeated for performance decisions. The board measurement covers GET / only, with no streaming clients.

## Recorded run

Linux: Linux-6.8.0-163-generic-x86_64-with-glibc2.39. CPU: AMD Ryzen 9 9950X 16-Core Processor. Available CPU affinity: 4. Python: 3.12.3.

The packaged runtime was built at `97c63bca` on Linux x86-64 with both engines enabled. Service sources correspond to `1788078b`.

Full hashes, elapsed times, response sizes, CPU and RSS are in [services.json](services.json).

| Service | Engine | Clients | Requests/s | p50 ms | p95 ms | Server CPU s | Peak KiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| catalog | wasmi | 1 | 87.5 | 11.26 | 12.83 | 0.01 | 12004 |
| catalog | wasmi | 4 | 748.3 | 4.35 | 14.04 | 0.05 | 12004 |
| catalog | wasmi | 12 | 903.1 | 12.34 | 14.92 | 0.15 | 12004 |
| catalog | wasmtime | 1 | 94.1 | 10.57 | 10.81 | 0.02 | 34148 |
| catalog | wasmtime | 4 | 1934.0 | 1.18 | 10.06 | 0.01 | 34148 |
| catalog | wasmtime | 12 | 2443.6 | 3.97 | 11.68 | 0.05 | 34148 |
| stock-service | wasmi | 1 | 91.0 | 10.85 | 13.22 | 0.01 | 11968 |
| stock-service | wasmi | 4 | 1172.0 | 2.49 | 10.86 | 0.02 | 11968 |
| stock-service | wasmi | 12 | 1345.8 | 8.03 | 12.05 | 0.10 | 11968 |
| stock-service | wasmtime | 1 | 96.8 | 10.30 | 10.55 | 0.00 | 23800 |
| stock-service | wasmtime | 4 | 2726.9 | 0.58 | 10.07 | 0.01 | 23800 |
| stock-service | wasmtime | 12 | 4329.8 | 1.91 | 10.17 | 0.02 | 23800 |
| board | wasmi | 1 | 94.3 | 10.59 | 10.73 | 0.00 | 12032 |
| board | wasmi | 4 | 1345.8 | 2.04 | 10.52 | 0.03 | 12032 |
| board | wasmi | 12 | 1686.1 | 6.31 | 11.63 | 0.07 | 12032 |
| board | wasmtime | 1 | 96.8 | 10.29 | 10.45 | 0.00 | 25332 |
| board | wasmtime | 4 | 1271.3 | 0.63 | 10.47 | 0.01 | 25332 |
| board | wasmtime | 12 | 4235.6 | 1.97 | 10.03 | 0.01 | 25332 |

Guest sizes and response sizes

| Service | Guest bytes | Response bytes |
| --- | ---: | ---: |
| catalog | 153660 | 2611 |
| stock-service | 125715 | 112 |
| board | 116989 | 2668 |
