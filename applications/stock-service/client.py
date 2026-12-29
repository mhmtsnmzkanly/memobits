#!/usr/bin/env python3
"""Loopback transport for the stock REST API."""
import argparse
import json
import sys
import urllib.error
import urllib.parse
import urllib.request

OPENER = urllib.request.build_opener(urllib.request.ProxyHandler({}))


def request(port, method, path, payload=None):
    if not 1 <= port <= 65535:
        raise ValueError("invalid port")
    data = None if payload is None else json.dumps(payload, separators=(",", ":")).encode()
    headers = {} if data is None else {"Content-Type": "application/json"}
    req = urllib.request.Request(f"http://127.0.0.1:{port}{path}", data=data,
                                 headers=headers, method=method)
    try:
        with OPENER.open(req, timeout=15) as response:
            return response.status, response.read()
    except urllib.error.HTTPError as error:
        return error.code, error.read()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--port", type=int, default=18082)
    sub = parser.add_subparsers(dest="command", required=True)
    products = sub.add_parser("products")
    products.add_argument("--query", default="")
    orders = sub.add_parser("orders")
    orders.add_argument("--product", type=int, default=0)
    for p in (products, orders):
        p.add_argument("--limit", type=int, default=20)
        p.add_argument("--offset", type=int, default=0)
    for command in ("order", "adjust"):
        p = sub.add_parser(command)
        p.add_argument("reference")
        p.add_argument("product", type=int)
        p.add_argument("amount", type=int)
    sub.add_parser("export").add_argument("product", type=int)
    sub.add_parser("shutdown")
    args = parser.parse_args()
    method, path, payload = "GET", "", None
    if args.command in ("products", "orders"):
        query = {"limit": args.limit, "offset": args.offset}
        query["q" if args.command == "products" else "product"] = (
            args.query if args.command == "products" else args.product)
        path = "/" + args.command + "?" + urllib.parse.urlencode(query)
    elif args.command in ("order", "adjust"):
        method = "POST"
        path = "/orders" if args.command == "order" else "/adjustments"
        payload = {"reference": args.reference, "product": args.product, "amount": args.amount}
    elif args.command == "export":
        path = f"/export/{args.product}"
    else:
        method, path, payload = "POST", "/shutdown", {"confirm": "shutdown"}
    try:
        status, body = request(args.port, method, path, payload)
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
        return 1
    if args.command == "export" and status == 200:
        sys.stdout.buffer.write(body)
    else:
        print(body.decode("utf-8", errors="replace"))
    return 0 if 200 <= status < 300 else 1


if __name__ == "__main__":
    sys.exit(main())
