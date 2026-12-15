"""Exercise every short-page length and match mask, including dirty padding."""

import struct
import sys
from pathlib import Path


def vectors():
    key = 0xFEDCBA9876543210
    for length in range(1, 7):
        for mask in range(64):
            # Half of the near misses differ only in the high 32 bits.
            slots = [
                key if mask & (1 << j) else key ^ (1 << (j * 11)) for j in range(6)
            ]
            result = next((j for j in range(length) if slots[j] == key), 6)
            yield struct.pack("<7Q2I", key, *slots, length, result)


if __name__ == "__main__":
    Path(sys.argv[1]).write_bytes(b"".join(vectors()))
