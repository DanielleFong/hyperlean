"""Use a local HyperLean worker from one or many cooperating agents."""

import argparse
import json
import socket
import sys
from pathlib import Path


class Client:
    def __init__(self, path):
        self.sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        self.sock.connect(str(path))
        self.reply = self.sock.makefile("rb")

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.reply.close()
        self.sock.close()

    def call(self, op, parent="", fragment=""):
        msg = {"op": op, "parent": parent, "fragment": fragment}
        self.sock.sendall(json.dumps(msg, ensure_ascii=False).encode() + b"\n")
        raw = self.reply.readline()
        if not raw:
            raise ConnectionError("worker closed without answering")
        return json.loads(raw)


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("socket", type=Path)
    cli.add_argument("action", choices=["hello", "check", "fork", "drop"])
    cli.add_argument("input", nargs="?", type=Path)
    cli.add_argument("--parent")
    cli.add_argument("--sha256", help="refuse a worker using any other root digest")
    args = cli.parse_args()
    with Client(args.socket) as c:
        hello = c.call("hello")
        if args.sha256 and hello["sha256"] != args.sha256:
            cli.error("base SHA-256 mismatch")
        if args.action == "hello":
            return hello
        if args.action == "drop" and not args.parent:
            cli.error("drop needs --parent")
        fragment = ""
        if args.action in {"check", "fork"}:
            if not args.input:
                cli.error("pass a fragment file")
            fragment = args.input.read_bytes().decode("utf-8")
        return c.call(args.action, args.parent or hello["root"], fragment)


if __name__ == "__main__":
    result = main()
    print(json.dumps(result))
    sys.exit(0 if result.get("ok") else 1)
