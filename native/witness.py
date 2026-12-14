"""Exercise the C byte traversal against Rust with arbitrary prefix and suffix bits."""

import ctypes as c
import random
import struct
import subprocess
import sys
from pathlib import Path


class BitString(c.Structure):
    _fields_ = [("arr", c.c_char_p), ("len", c.c_size_t), ("offset", c.c_size_t)]


def compare(tmp):
    c_hash = c.CDLL(str(tmp / "reference.so")).simplicity_sha256_bitstring
    c_hash.argtypes = [c.POINTER(c.c_uint32), c.POINTER(BitString)]
    c_hash.restype = None
    stream = bytearray()
    expected = []
    rng = random.Random(0)
    # Every residue modulo 512, with and without a preceding block. Flip all unused
    # bits to expose implementations that accidentally include them in the hash.
    for offset in range(8):
        for length in range(1025):
            size = (offset + length + 7) // 8
            data = rng.randbytes(size)
            inside = ((1 << length) - 1) << (8 * size - offset - length)
            flipped = (int.from_bytes(data, "big") ^ (~inside & ((1 << (8 * size)) - 1))).to_bytes(size, "big")
            for start, buf in ((offset, data), (offset + 8, b"\xff" + flipped)):
                stream.extend(struct.pack(">HH", start, length) + buf)
                words = (c.c_uint32 * 8)()
                c_hash(words, c.byref(BitString(buf, length, start)))
                expected.append((start, length, struct.pack(">8I", *words)))
            if expected[-2][2] != expected[-1][2]:
                raise ValueError(f"C hash depends on surrounding bits at offset {offset}, length {length}")

    rust = subprocess.check_output([tmp / "digests"], input=stream)
    for (offset, length, digest), (actual,) in zip(expected, struct.iter_unpack("32s", rust), strict=True):
        if digest != actual:
            raise ValueError(f"C/Rust mismatch at offset {offset}, length {length}")
    print(f"{len(expected)} compact witness hashes agree across C and Rust")


if __name__ == "__main__":
    compare(Path(sys.argv[1]))
