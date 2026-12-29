# Native HTTP measurements

Run on Linux with the default-profile packaged compiler and runtime from the same build. From the repository root, using a fresh output file if preserving prior results.

```bash
python3 benchmarks/maturity/services.py --bin /path/to/package/default --output /tmp/services.json
```

The harness builds each guest once, then runs those same bytes with Wasmi and Wasmtime. Each run uses a private temporary SQLite database and policy, an ephemeral numeric loopback port, one warmup GET, and a protected shutdown. It checks status, a content marker, identical response bytes on every request, and matching response hashes across engines. No external traffic is generated. The temporary files are removed after the run. A port is selected by binding and releasing a socket, so a competing local process can win the bind race.

Each client sends 12 sequential requests over new connections. Client groups run in order at 1, 4 and 12 clients. This is a closed-loop test with no imposed arrival rate. Latencies include connection establishment and reading the complete body. Percentiles use nearest rank. Throughput includes thread-pool setup and teardown. Server CPU time is the change in user and system ticks in /proc, excluding client CPU. VmHWM is the process lifetime peak RSS through that group, including startup. CPU resolution is 10 ms on the recorded host. Very short runs are sensitive to scheduling and should be repeated for performance decisions. The board measurement covers GET / only, with no streaming clients.

## Recorded run

Linux: Linux-6.8.0-163-generic-x86_64-with-glibc2.39. CPU: AMD Ryzen 9 9950X 16-Core Processor. Available CPU affinity: 4. Python: 3.12.3.

Runtime: mb-runtime 0.1.0 (x86_64-unknown-linux-gnu, default, revision 1650e46def969f45bb4120a7b135626be29da998).

Full hashes, elapsed times, response sizes, CPU and RSS are in [services.json](services.json).

| Service | Engine | Clients | Requests/s | p50 ms | p95 ms | Server CPU s | Peak KiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| catalog | wasmi | 1 | 88.7 | 11.27 | 11.34 | 0.01 | 11912 |
| catalog | wasmi | 4 | 804.5 | 4.12 | 11.54 | 0.05 | 11912 |
| catalog | wasmi | 12 | 880.7 | 12.32 | 16.32 | 0.15 | 11912 |
| catalog | wasmtime | 1 | 92.7 | 10.71 | 11.22 | 0.00 | 26664 |
| catalog | wasmtime | 4 | 1774.4 | 1.29 | 11.20 | 0.03 | 26664 |
| catalog | wasmtime | 12 | 2536.4 | 3.62 | 11.92 | 0.04 | 26664 |
| stock-service | wasmi | 1 | 91.5 | 10.91 | 11.15 | 0.01 | 11920 |
| stock-service | wasmi | 4 | 1217.0 | 2.46 | 11.10 | 0.03 | 11920 |
| stock-service | wasmi | 12 | 1454.4 | 7.22 | 13.01 | 0.09 | 11920 |
| stock-service | wasmtime | 1 | 95.8 | 10.43 | 10.52 | 0.01 | 21976 |
| stock-service | wasmtime | 4 | 2849.7 | 0.56 | 9.88 | 0.00 | 21976 |
| stock-service | wasmtime | 12 | 4783.1 | 1.62 | 10.12 | 0.03 | 21976 |
| board | wasmi | 1 | 93.4 | 10.66 | 10.88 | 0.00 | 11668 |
| board | wasmi | 4 | 1323.4 | 2.21 | 10.46 | 0.03 | 11668 |
| board | wasmi | 12 | 1675.7 | 6.22 | 11.47 | 0.07 | 11668 |
| board | wasmtime | 1 | 96.9 | 10.32 | 10.45 | 0.01 | 23088 |
| board | wasmtime | 4 | 1725.0 | 0.63 | 10.68 | 0.00 | 23088 |
| board | wasmtime | 12 | 4512.5 | 1.75 | 9.89 | 0.03 | 23088 |

Guest sizes and response sizes

| Service | Guest bytes | Response bytes |
| --- | ---: | ---: |
| catalog | 136236 | 2611 |
| stock-service | 114939 | 112 |
| board | 102451 | 2668 |
