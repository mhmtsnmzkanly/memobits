#!/usr/bin/env python3
"""Measure native HTTP services on Linux using private loopback listeners."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import http.client
import importlib.util
import json
import math
import os
from pathlib import Path
import platform
import secrets
import socket
import subprocess
import tempfile
import time
import urllib.parse

ROOT = Path(__file__).resolve().parents[2]
CASES = {
    "catalog": ("/", b"Riverfront Makers Market"),
    "stock-service": ("/products", b"Copper spool"),
    "board": ("/", b"Relay"),
}


def load_policy(name):
    spec = importlib.util.spec_from_file_location("service_policy", ROOT / "examples" / "services" / name / "policy.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def digest(data):
    return hashlib.sha256(data).hexdigest()


def free_port():
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        return sock.getsockname()[1]


def request(port, path, method="GET", body=None, json_body=False):
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=30)
    try:
        headers = {"Connection": "close"}
        if body is not None:
            body = json.dumps(body, separators=(",", ":")) if json_body else urllib.parse.urlencode(body)
            headers["Content-Type"] = "application/json" if json_body else "application/x-www-form-urlencoded"
        conn.request(method, path, body, headers)
        response = conn.getresponse()
        return response.status, response.read()
    finally:
        conn.close()


def process_stats(pid):
    # Fields after the final ')' begin at field 3. utime and stime are 14 and 15.
    stat = Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()
    status = Path(f"/proc/{pid}/status").read_text().splitlines()
    peak = next(int(line.split()[1]) for line in status if line.startswith("VmHWM:"))
    return int(stat[11]) + int(stat[12]), peak


def percentile(values, fraction):
    return sorted(values)[math.ceil(len(values) * fraction) - 1]


def measure(name, engine, image, runtime, work):
    policy_module = load_policy(name)
    port = free_port()
    database = work / "service.sqlite"
    key = secrets.token_hex(32)
    if name == "catalog":
        policy = policy_module.policy(database, port, key)
    else:
        policy = policy_module.policy(database, port)
    policy_path = work / "policy.json"
    with policy_path.open("x") as f:
        os.chmod(policy_path, 0o600)
        json.dump(policy, f)
    path, marker = CASES[name]
    rows = []
    with (work / "runtime.log").open("w+") as log:
        process = subprocess.Popen([str(runtime), "platform", str(image), "--policy", str(policy_path),
                                    "--engine", engine], stdout=log, stderr=subprocess.STDOUT)
        try:
            deadline = time.monotonic() + 45
            while True:
                if process.poll() is not None:
                    log.seek(0)
                    raise RuntimeError(f"{name} startup failed: {log.read()}")
                try:
                    status, reference = request(port, path)
                    break
                except (OSError, http.client.HTTPException):
                    if time.monotonic() > deadline:
                        raise TimeoutError(f"{name} startup timed out")
                    time.sleep(.05)
            if status != 200 or marker not in reference:
                raise ValueError(f"{name} warmup returned {status} {reference[:120]!r}")
            reference_hash = digest(reference)

            def one(_):
                start = time.perf_counter()
                status, data = request(port, path)
                elapsed = (time.perf_counter() - start) * 1000
                if status != 200 or data != reference:
                    raise ValueError(f"{name} response mismatch: {status} {data[:120]!r}")
                return elapsed

            for clients in (1, 4, 12):
                count = clients * 12
                before, _ = process_stats(process.pid)
                start = time.perf_counter()
                # Each client sends its next request only after the previous response.
                def client(_):
                    return [one(i) for i in range(12)]
                with ThreadPoolExecutor(max_workers=clients) as pool:
                    samples = [v for batch in pool.map(client, range(clients)) for v in batch]
                elapsed = time.perf_counter() - start
                after, peak = process_stats(process.pid)
                rows.append({"clients": clients, "requests": count, "seconds": elapsed,
                             "requests_per_second": count / elapsed,
                             "p50_ms": percentile(samples, .50), "p95_ms": percentile(samples, .95),
                             "server_cpu_seconds": (after - before) / os.sysconf("SC_CLK_TCK"),
                             "server_peak_rss_kib": peak, "response_bytes": len(reference)})
            if name == "catalog":
                shutdown = {"key": key}
            elif name == "board":
                status, session = request(port, "/session")
                if status != 200:
                    raise ValueError("Board session failed")
                shutdown = {"csrf": json.loads(session)["rows"][0][0]}
            else:
                shutdown = {"confirm": "shutdown"}
            status, _ = request(port, "/shutdown", "POST", shutdown, json_body=name == "stock-service")
            if status != 200 or process.wait(timeout=15) != 0:
                raise RuntimeError(f"{name} graceful shutdown failed")
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()
    return {"service": name, "engine": engine, "path": path, "guest_sha256": digest(image.read_bytes()),
            "guest_bytes": image.stat().st_size, "response_sha256": reference_hash, "rows": rows,
            "graceful_shutdown": True}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--bin", type=Path, required=True, help="Directory containing mb and mb-runtime")
    parser.add_argument("--output", type=Path, required=True, help="Write JSON results here")
    args = parser.parse_args()
    binary = args.bin.resolve()
    env = dict(os.environ, MEMOBITS_MB=str(binary / "mb"))
    results = []
    with tempfile.TemporaryDirectory(prefix="mb-services-") as tmp:
        work = Path(tmp)
        for name in CASES:
            project = ROOT / "examples" / "services" / name
            if not project.is_dir():
                continue
            image = work / (name + ".wasm")
            subprocess.run(["python3", str(ROOT / "examples/libraries/mb-http/build.py"), str(project), str(image)],
                           env=env, check=True)
            pair = []
            for engine in ("wasmi", "wasmtime"):
                session = work / (name + "-" + engine)
                session.mkdir(mode=0o700)
                result = measure(name, engine, image, binary / "mb-runtime", session)
                pair.append(result)
                print(name, engine, json.dumps(result["rows"]), flush=True)
            if pair[0]["response_sha256"] != pair[1]["response_sha256"]:
                raise ValueError(f"{name} engines produced different responses")
            results.extend(pair)
    cpu_model = next((line.split(":", 1)[1].strip()
                      for line in Path("/proc/cpuinfo").read_text().splitlines()
                      if line.startswith("model name")), "unknown")
    report = {"os": platform.platform(), "machine": platform.machine(), "cpu_model": cpu_model,
              "python": platform.python_version(), "cpu_count": os.cpu_count(),
              "cpu_affinity_count": len(os.sched_getaffinity(0)),
              "clock_ticks_per_second": os.sysconf("SC_CLK_TCK"),
              "compiler_sha256": digest((binary / "mb").read_bytes()),
              "runtime_sha256": digest((binary / "mb-runtime").read_bytes()),
              "runtime_version": subprocess.check_output([str(binary / "mb-runtime"), "--version"], text=True).strip(),
              "model": "closed loop; 12 sequential requests per client; new HTTP connection per request; nearest-rank percentiles",
              "results": results}
    args.output.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
