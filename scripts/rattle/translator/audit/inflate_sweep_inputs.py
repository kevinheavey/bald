"""Exercise consecutive fast batches with a live 32 KiB history."""
from dataclasses import replace
from random import Random

from deflate_wire import DIST, FIXED
from inflate_payload_cases import Case, HISTORY
from inflate_payload_inputs import DEEP_LIT, DEEP_DIST, Wire, cached_pair, token
from inflate_table_cases import TIGHT_LIT, TIGHT_DIST


def thresholds():
    for code, n, count in ((257, 56, 5), (285, 50, 260)):
        w = cached_pair(code)
        for b in range(8):
            need = (n - b + 7) // 8
            for spare, room in ((14, 260), (15, 259), (15, 260), (16, 261)):
                job = w.case(b, need + spare, room=count + room)
                yield replace(job, history=HISTORY[:-2], size=32768)


def circle():
    # Distances span the end, start and new output parts of a match.
    # Poison the initialized padding to check wide stores after filled.
    rng = Random(321)
    for size in (256, 512, 32768):
        for next_ in (0, 1, 15, 30, 31, 32, 57, 253):
            history = rng.randbytes(size + next_)
            for distance in (1, 3, 31, 32, 33, 64, 255, 256):
                if distance <= 3:
                    slot, k = distance - 1, 0
                elif distance <= 32:
                    slot, k = 9, distance - 25
                elif distance == 33:
                    slot, k = 10, 0
                elif distance == 64:
                    slot, k = 11, 15
                else:
                    slot, k = 15, distance - 193
                for code in (257, 281, 285):
                    w = token(FIXED, DIST, (), code, 0, slot, k)
                    w.symbol(FIXED, 65).symbol(FIXED, 256)
                    yield replace(w.case(next_ % 8, 32, room=521), history=history, size=size)


def errors():
    for b in range(8):
        for slot in (0, 29, 30, 31):
            for code in (257, 285):
                first = token(FIXED, DIST, (0, 1), 257, 0, 0, 0)
                second = token(FIXED, DIST, (255,), code, 0, slot, 0)
                first.put(second.x, second.n).symbol(FIXED, 256)
                yield first.case(b, 32, room=1024)
        for bad in (286, 287):
            w = Wire()
            for c in (1, 2, 255, 3, 4, bad):
                w.symbol(FIXED, c)
            yield w.case(b, 21, room=270)


def pieces():
    # The 258-byte matches leave 16 bytes for the slow path. Adding
    # 14 leading literals and two immediately before the last match
    # instead fills a whole 256 KiB piece exactly in the fast loop.
    for l, d in ((FIXED, DIST), (DEEP_LIT, DEEP_DIST), (TIGHT_LIT, TIGHT_DIST)):
        rng = Random(4321)
        w = Wire()
        for _ in range(1017):
            w.symbol(l, 285).symbol(d, 0)
        w.symbol(l, 256)
        for b in (0, 7):
            job = w.case(b, (w.n + 7) // 8 + 15, room=256 * 1024)
            yield l, d, replace(job, history=b"a", size=32768)
        exact = Wire()
        for _ in range(14):
            exact.symbol(l, 0)
        for _ in range(1015):
            exact.symbol(l, 285).symbol(d, 0)
        exact.symbol(l, 0).symbol(l, 0).symbol(l, 285).symbol(d, 0).symbol(l, 256)
        yield l, d, exact.case(0, (exact.n + 7) // 8 + 15, room=256 * 1024)
        for _ in range(60):
            job = Case(rng.randrange(8), rng.getrandbits(32), rng.randbytes(512),
                       rng.choice((512, 1024, 8192)), b"", rng.randbytes(rng.randrange(1024)), 512)
            yield l, d, job


def groups():
    yield "consecutive", DEEP_LIT, DEEP_DIST, thresholds()
    yield "window", (), (), circle()
    yield "continuation", (), (), errors()
    long = list(pieces())
    for name, l, d in (("fixed", FIXED, DIST), ("deep", DEEP_LIT, DEEP_DIST),
                       ("tight", TIGHT_LIT, TIGHT_DIST)):
        yield name + "-runs", l if l != FIXED else (), d if d != DIST else (), (job for a, _, job in long if a == l)
