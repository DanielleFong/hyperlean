"""Check one-shot refusal, branch isolation and client operation."""

import asyncio
import hashlib
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from client import Client
from swarm import BINARY, start

EX = ROOT / "examples"
BASE = EX / "base-zero.ndjson"
GOOD = (EX / "fresh.ndjson").read_text()
BAD = (EX / "fresh-wrong.ndjson").read_text()


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def checks(path, good):
    with Client(path) as client:
        hello = client.call("hello")
        root = hello["root"]
        require(client.call("check", root, GOOD)["ok"] == good, "wrong parent")
        require(not client.call("check", root, BAD)["ok"], "bad proof")
        if not good:
            return
        fork = client.call("fork", root, GOOD)["handle"]
        require(not client.call("check", fork, GOOD)["ok"], "duplicate")
        require(client.call("check", root, GOOD)["ok"], "mutated root")
        require(client.call("drop", fork)["ok"], "drop")
        require(not client.call("check", fork, GOOD)["ok"], "stale handle")


async def main():
    p = await asyncio.to_thread(
        subprocess.run, [BINARY, BASE, "2", "check"], capture_output=True, check=True
    )
    require(json.loads(p.stdout)["status"] == "ready", "missing positive result")
    with TemporaryDirectory(dir="/tmp") as tmp:
        sock = Path(tmp) / "hl.sock"
        for path in [BASE, EX / "base-one.ndjson"]:
            key = hashlib.sha256(path.read_bytes()).hexdigest()
            async with start(path, 2, sock, key):
                await asyncio.to_thread(checks, sock, path == BASE)
    print(
        "PASS base check, context swap, bad proof, duplicate, fork, drop and stale handle"
    )


if __name__ == "__main__":
    asyncio.run(main())
