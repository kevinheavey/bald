"""Independent decoder for the length-prefixed pairs from levels.rs."""
import sys
import zlib


def decode(stream):
    decoder = zlib.decompressobj()
    try:
        data = decoder.decompress(stream) + decoder.flush()
    except zlib.error:
        return None
    return data if decoder.eof and not decoder.unused_data else None


def part(header):
    size = int.from_bytes(header, "little")
    data = sys.stdin.buffer.read(size)
    if len(header) != 8 or len(data) != size:
        raise ValueError("incomplete test input")
    return data


count = 0
while header := sys.stdin.buffer.read(8):
    expected = part(header)
    stream = part(sys.stdin.buffer.read(8))
    if decode(stream) != expected:
        raise ValueError(f"case {count} did not round trip")
    for damaged in (stream[:-1], stream + b"x", bytes([stream[0] ^ 1]) + stream[1:],
                    stream[:-1] + bytes([stream[-1] ^ 1])):
        if decode(damaged) is not None:
            raise ValueError(f"case {count} accepted a damaged stream")
    count += 1
if not count:
    raise ValueError("no zlib cases")
