"""Transport adapter for a validated importer summary. Input is stdin."""
import argparse
import http.client
import re
import subprocess

from verify import MB, HERE


def submit(port):
    if not 1024 <= port <= 65535:
        raise ValueError("port must be between 1024 and 65535")
    process = subprocess.Popen(
        [str(MB), "run", "--project", str(HERE / "project.toml"),
         "--allow", "console", "--no-fuel-limit"], stdin=None,
        stdout=subprocess.PIPE)
    summary = None
    for line in process.stdout:
        if re.fullmatch(rb"rows=[1-9]\d* errors=0 quantity=\d+ bytes=\d+ fingerprint=\d+\n", line):
            summary = line
        else:
            print(line.decode("utf-8"), end="", flush=True)
        if line.startswith(b"Result:") and line != b"Result: i32(0)\n":
            summary = None
    if process.wait() != 0 or summary is None:
        raise RuntimeError("import failed; nothing submitted")
    # Numeric loopback only. No proxy, redirects, credentials or external URL.
    connection = http.client.HTTPConnection("127.0.0.1", port, timeout=5)
    try:
        connection.request("POST", "/imports", body=summary,
                           headers={"Content-Type": "text/plain; charset=utf-8"})
        response = connection.getresponse()
        if response.status != 200:
            raise RuntimeError(f"local service returned {response.status}")
        response.read(1024)
    finally:
        connection.close()
    print("Summary submitted to loopback service")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--port", type=int, required=True)
    submit(parser.parse_args().port)
