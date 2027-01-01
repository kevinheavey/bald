"""All Zstd descriptor encodings, field cuts and skippable magic values."""
from collections import Counter
from struct import Struct

MAGIC = b"\x28\xb5\x2f\xfd"
FIRST_SKIP = 0x184D2A50
ROW = Struct("<18Q")
STAGES = ("ok", "bad_magic", "skip", "magic", "descriptor", "window", "dictionary", "content_size")


def widths(d):
    single = bool(d & 32)
    return int(not single), (0, 1, 2, 4)[d & 3], (int(single), 2, 4, 8)[d >> 6]


def expected(packet):
    answer = [0] * 18

    def cut(tag):
        answer[0], answer[1], answer[17] = tag, len(packet), 1
        return answer

    if len(packet) < 4:
        return cut(3)
    if packet[:4] != MAGIC:
        num = int.from_bytes(packet[:4], "little")
        if FIRST_SKIP <= num < FIRST_SKIP + 16:
            if len(packet) < 8:
                return cut(4)
            answer[:5] = 2, 8, 0, num, int.from_bytes(packet[4:8], "little")
        else:
            answer[:4] = 1, 4, 0, num
        return answer
    if len(packet) < 5:
        return cut(4)
    d = packet[4]
    sizes = widths(d)
    cursor = 5
    fields = []
    for stage, width in enumerate(sizes, 5):
        end = cursor + width
        if end > len(packet):
            return cut(stage)
        fields.append(int.from_bytes(packet[cursor:end], "little"))
        cursor = end
    window, ident, size = fields
    if sizes[2] == 2:
        size += 256
    single = bool(d & 32)
    span = size if single else (8 + (window & 7)) << (7 + (window >> 3))
    answer[1:17] = (cursor, cursor, d, window, int(ident != 0), ident, size, int(window == 255),
                    span, d >> 6, int(bool(d & 8)), int(single), int(bool(d & 4)), d & 3, sizes[2], sizes[1])
    return answer


def examples():
    yield from (b"", MAGIC, MAGIC + b"\x00", MAGIC + b"\x00\xff",
                MAGIC + b"\x23\x01\x02", MAGIC + b"\x60\x88", MAGIC + b"\x60\xb0\x01" + MAGIC,
                b"\0" * 10, FIRST_SKIP.to_bytes(4, "little") + b"\xff" * 4 + MAGIC)


def packets():
    yield from examples()
    for magic in range(FIRST_SKIP - 1, FIRST_SKIP + 17):
        for size in (0, 1, 0x01020304, 0xffffffff):
            header = magic.to_bytes(4, "little") + size.to_bytes(4, "little")
            for end in range(9):
                yield header[:end]
            yield header + MAGIC
    for d in range(256):
        n = sum(widths(d))
        prefix = MAGIC + bytes([d])
        header = prefix + bytes(23 * i % 256 for i in range(1, n + 1))
        for end in range(len(header) + 1):
            yield header[:end]
        for full in (header, prefix + bytes(n), prefix + b"\xff" * n):
            yield full + MAGIC
    for w in range(256):
        yield MAGIC + bytes((0, w)) + b"\x01\x00\x00"
        yield MAGIC + bytes((0xdf, w)) + b"\xff" * 12 + MAGIC


def data(samples):
    requests = bytearray()
    answers = bytearray()
    stats = Counter()
    for sample in samples:
        requests.append(len(sample))
        requests.extend(sample)
        row = expected(sample)
        stats[STAGES[row[0]]] += 1
        stats["window_too_big"] += row[8]
        answers.extend(ROW.pack(*row))
    return bytes(requests), bytes(answers), stats
