"""One local Unix socket for cooperating clients, backed by a proof-carrying Lean session."""

import argparse
import asyncio
import json
import os
import secrets
import sys
import hashlib
import shutil
from contextlib import asynccontextmanager, contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BINARY = HERE / "bin/hyperlean-worker"
if not BINARY.exists():
    BINARY = HERE / ".lake/build/bin/hyperlean-worker"


@contextmanager
def snapshot(path, folder):
    """Pin the worker's input to an unlinked private file descriptor."""
    copy = folder / "input.ndjson"
    shutil.copyfile(path, copy)
    copy.chmod(0o400)
    with copy.open("rb") as f:
        copy.unlink()
        yield f


def digest(f):
    return hashlib.file_digest(f, "sha256").hexdigest()


LIMIT = 16 * 1024 * 1024
MAX_LINE = 2 * LIMIT + 4096


def line(obj):
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":")).encode() + b"\n"


def refused(why):
    return {"ok": False, "status": why}


class Broker:
    """One owner serializes handle allocation and all worker reads."""

    def __init__(self, process, root_hash, ready):
        self.process = process
        self.base = secrets.token_hex(24)
        self.ids = {self.base: 0}
        self.root_hash = root_hash
        self.ready = ready
        self.lock = asyncio.Lock()
        self.pending = {}
        self.checks = 0
        self.joined = 0

    async def submit(self, request):
        if not isinstance(request, dict):
            return refused("request")
        op = request.get("op")
        if op == "hello":
            return {
                "ok": True,
                "root": self.base,
                "sha256": self.root_hash,
                "states": len(self.ids),
                "executed": self.checks,
                "coalesced": self.joined,
            }
        state = request.get("parent")
        body = request.get("fragment", "")
        if not isinstance(state, str) or state not in self.ids:
            return refused("unknown")
        if op not in ("check", "fork", "drop") or not isinstance(body, str):
            return refused("request")
        if op == "drop" and state == self.base:
            return refused("root")
        if len(body.encode()) > LIMIT:
            return refused("too-large")
        if op != "check":
            return await self.send(op, state, body)
        # Only identical simultaneous reads share work. No positive verdict
        # survives completion. Fork/drop operations are ordered independently.
        key = (state, body)
        if key in self.pending:
            self.joined += 1
            return await asyncio.shield(self.pending[key])
        task = asyncio.create_task(self.send(op, state, body))
        self.pending[key] = task
        task.add_done_callback(lambda _: self.pending.pop(key, None))
        return await asyncio.shield(task)

    async def send(self, op, state, body):
        async with self.lock:
            if state not in self.ids:
                return refused("unknown")
            proc = self.process
            if proc.returncode is not None:
                return refused("worker-lost")
            self.checks += 1
            proc.stdin.write(
                line({"op": op, "parent": self.ids[state], "fragment": body})
            )
            await proc.stdin.drain()
            raw = await proc.stdout.readline()
            if not raw:
                return refused("worker-lost")
            data = json.loads(raw)
            handle = data.pop("handle")
            if data.get("ok"):
                if op == "fork":
                    token = secrets.token_hex(24)
                    self.ids[token] = handle
                    data["handle"] = token
                elif op == "drop":
                    del self.ids[state]
            return data

    async def connection(self, reader, writer):
        try:
            while raw := await reader.readline():
                try:
                    result = await self.submit(json.loads(raw))
                except (ValueError, UnicodeError, RecursionError):
                    result = refused("malformed")
                writer.write(line(result))
                await writer.drain()
        except (ConnectionError, ValueError):
            pass
        finally:
            writer.close()


@asynccontextmanager
async def start(path, jobs, socket, expected=None):
    # Clone then unlink. The hash and reader refer to the same protected bytes.
    with TemporaryDirectory() as tmp, snapshot(path, Path(tmp)) as src:
        key = digest(src)
        if expected and key != expected:
            raise ValueError("base digest mismatch")
        src.seek(0)
        fd = src.fileno()
        worker = await asyncio.create_subprocess_exec(
            BINARY,
            f"/dev/fd/{fd}",
            str(jobs),
            "serve",
            pass_fds=(fd,),
            env={**os.environ, "LEAN_NUM_THREADS": str(jobs)},
            stdin=asyncio.subprocess.PIPE,
            stdout=asyncio.subprocess.PIPE,
        )
        try:
            response = await worker.stdout.readline()
            if not response or json.loads(response).get("status") != "ready":
                raise ValueError(f"base refused {response[:160]!r}")
            broker = Broker(worker, key, json.loads(response))
            # Refuse an existing listener instead of unlinking another session.
            if os.path.lexists(socket):
                raise FileExistsError(socket)
            server = await asyncio.start_unix_server(
                broker.connection, path=socket, limit=MAX_LINE
            )
            try:
                socket.chmod(0o600)
                async with server:
                    yield broker
            finally:
                # Python 3.13+ also cleans up sockets at server close.
                if sys.version_info < (3, 13):
                    socket.unlink(missing_ok=True)
        finally:
            worker.stdin.close()
            try:
                await asyncio.wait_for(worker.wait(), 10)
            except TimeoutError:
                worker.kill()
                await worker.wait()


async def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("base", type=Path)
    parser.add_argument("--socket", type=Path, required=True)
    parser.add_argument("--sha256")
    parser.add_argument("--jobs", type=int, default=14, choices=range(1, 65))
    args = parser.parse_args()
    os.umask(0o077)
    async with start(
        args.base.resolve(), args.jobs, args.socket, args.sha256
    ) as broker:
        print(
            json.dumps({**broker.ready, **await broker.submit({"op": "hello"})}),
            flush=True,
        )
        await asyncio.Event().wait()


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        pass
