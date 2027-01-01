"""Check DEFLATE dispatch and restart on a live window and running Adler sum."""
import argparse
from pathlib import Path

import adler_assembly
import inflate_continue
import inflate_payload as payload
import inflate_resume as resume
import inflate_resume_sessions as cases
import inflate_stream_source as source
import inflate_tables
from miniz_trace import observe
import zlib_stream

CHUNKS = (63, 5535, 5567, 11135)


def stripes():
    # A length of 32k+31 leaves exactly k stripes for every initial
    # alignment. The four chunks stay below one complete ring.
    wire = cases.Wire()
    matches, literals = divmod(sum(CHUNKS), 258)
    for i in range(literals):
        wire.symbol(cases.FIXED, i)
    for _ in range(matches):
        wire.symbol(cases.FIXED, 285).symbol(cases.DIST, 0)
    wire.symbol(cases.FIXED, 256)
    n = (wire.n + 7) // 8 + 15
    yield cases.Session(wire.case(0, n), tuple((n, size) for size in CHUNKS), 32768)


class Corpus:
    @staticmethod
    def groups():
        yield from cases.groups()
        yield "stripes", (), (), stripes()

    @staticmethod
    def group(l, d, sessions):
        return cases.group(l, d, sessions, live_window=True)


def machine(program):
    resume.machine(program)
    adler_assembly.machine(program)


def raw_machine(program):
    payload.raw_machine(program)
    zlib_stream.machine(program)


def trace(gdb, work, programs):
    resume.trace(gdb, work, programs, group=Corpus.group)
    request, reply, stats = Corpus.group((), (), stripes())
    if stats["adler_bytes"] != sum(CHUNKS):
        raise ValueError("short Adler probe")
    sizes = ["$rdx"]
    for name, symbol in (("strict", "adler::packed::adler32_avx2_help"),
                         ("raw_unproved", "zlib_rs::adler32::avx2::adler32_avx2")):
        targets = {"check": (symbol, sizes)}
        expected = []
        if name == "strict":
            targets["stripes"] = (adler_assembly.SYMBOL, ["$rcx"])
        for size in CHUNKS:
            expected.append(f"check {size}")
            if name == "strict":
                expected.extend(f"stripes {n}" for n in adler_assembly.groups(size, 0))
        hits, answer = observe(work, programs[name], gdb, request, targets)
        if hits != expected or answer != reply:
            raise ValueError(("review Adler updates", name, hits, expected))
        print("observed Adler calls", name, hits, flush=True)


CALL = "window.extend(w.filled(), true, checksum);"
WINDOW = "window.size, window.next, window.have, seed,"
MUTATIONS = [
    (CALL, CALL.replace("true", "false"), "goal returns-clause-adler,"),
    (CALL, CALL.replace("w.filled()", "&[]"), "goal returns-clause-history,"),
    (CALL, "*checksum = 1;\n    " + CALL, "goal returns-clause-adler,"),
    (CALL, CALL + "\n    " + CALL, "goal returns-clause-history,"),
    (WINDOW, WINDOW.replace("window.next", "0"), "goal returns-clause-effect,"),
    (WINDOW, WINDOW.replace("window.have", "0"), "goal returns-clause-effect,"),
    (CALL + "\n    status", CALL + "\n    Status::default()", "goal returns-clause-effect,"),
]


def run(report, gdb):
    label, _ = inflate_tables.release.inputs(report)
    base = source.resume
    entry = base.entry
    b = entry.payload
    w = source.window

    class Projection:
        CASE = base.CASE
        validate = staticmethod(source.validate)
        additions = staticmethod(source.additions)

        @staticmethod
        def stage(root, src):
            source.stage(root, src, label)

    assets = (source.ASSETS, base.ASSETS, base.connect.CASE, base.connect.builder.CASE, entry.ASSETS,
              entry.CASE, b.bits.CASE, b.header.ASSETS, b.match.CASE, b.match.writer.CASE,
              w.CASE, adler_assembly.CASE, w.vector.CASE, w.vector.scalar.ROOT / "adler")
    changes = [("inflate_bits/src/lib.rt", *m) for m in MUTATIONS]
    with inflate_tables.decoder_clients(report, Projection, assets, machine, raw_machine, changes) as (work, programs):
        inflate_continue.exercise(programs, Corpus, "sessions")
        if gdb:
            trace(gdb, work, programs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="selected zlib-rs 0.6.9 Bald reach or release probe")
    parser.add_argument("--gdb", help="check fast refills and packed Adler calls across changes of writer")
    args = parser.parse_args()
    run(args.report.resolve(strict=True), args.gdb)
