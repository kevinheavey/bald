"""Static ELF symbol resolution across regular files and archives."""

from pathlib import Path
import shutil
import struct

from link_reference_tools import assemble, execute, require, run, symbol_table, sym64


def symbol_positions(data, name):
    offset, length, strings = symbol_table(data)
    positions = []
    for pos in range(offset, offset+length, 24):
        start = strings + struct.unpack_from("<I", data, pos)[0]
        if data[start:data.index(0, start)] == name.encode():
            positions.append(pos)
    return positions


def symbol_position(data, name):
    positions = symbol_positions(data, name)
    require(len(positions) == 1, (name, positions))
    return positions[0]


def images(ref, producers, case, inputs, code, *, bfd_flags=()):
    outputs = []
    for index, tool in enumerate([ref, *producers]):
        path = Path(f"static-{case}-{index}")
        if tool == ref:
            run(ref, "-o", path, *inputs)
            run(ref, "--check", path, *inputs)
        else:
            mode = bfd_flags if tool == "ld.bfd" else ["--no-incremental"]
            run(tool, *mode, "-static", "--build-id=none", "-o", path, *inputs)
        execute(path, code)
        run(ref, "--audit", path, *inputs)
        outputs.append((tool, path))
    return outputs


def visibility(ref, producers):
    start = assemble("vis-start", """
        .global _start
        .protected answer
        .hidden extra
        _start: call answer; add $extra,%eax; mov %eax,%edi; mov $60,%eax; syscall
    """)
    provider = assemble("vis-provider", """
        .global answer,extra
        .type answer,@function
        .hidden answer
        extra=3
        answer: mov count(%rip),%eax; ret
    """)
    data = assemble("vis-data", """
        .data
        .global count
        .protected count
        count: .long 39
    """)
    dormant = assemble("vis-dormant", """
        .hidden count
        .global unused
        unused: .quad count
    """)
    run("ar", "rcs", "vis.a", data, dormant, provider)
    for case, inputs in [
        ("regular", [start, provider, data]),
        ("lazy", ["--gc-sections", start, "vis.a"]),
        ("split", [start, provider, "vis.a"]),
    ]:
        for tool, path in images(ref, producers, case, inputs, 42):
            blob = bytearray(path.read_bytes())
            for name, other in [("answer", 2), ("extra", 2), ("count", 3), ("_start", 0)]:
                pos = symbol_position(blob, name)
                require(blob[pos+5] == other, (tool, case, name, blob[pos+5]))
                if tool == ref:
                    require(blob[pos+4] >> 4 == 1, (case, name, "wrong binding"))
                    damaged = blob.copy()
                    damaged[pos+5] ^= 1
                    Path("bad-vis").write_bytes(damaged)
                    run(ref, "--check", "bad-vis", *inputs, failure="image does not satisfy")
                    run(ref, "--audit", "bad-vis", *inputs, failure="visibility")
    # Even a losing weak definition contributes visibility. The same
    # merge applies to synthesized COMMON storage and command assignments.
    main = assemble("vis-merge", """
        .global _start
        .hidden extra,total
        .comm total,4,4
        _start: call answer; add $extra,%eax; add total(%rip),%eax
                mov %eax,%edi; mov $60,%eax; syscall
    """)
    weak = assemble("vis-weak", ".weak answer; .hidden answer; answer: mov $1,%eax; ret")
    strong = assemble("vis-strong", ".global answer; .protected answer; answer: mov $39,%eax; ret")
    for case, defs in [("weak-first", [weak, strong]), ("strong-first", [strong, weak])]:
        # The last definition of a name counts.
        inputs = ["--gc-sections", "--defsym=extra=30", main, "--defsym=extra=3", *defs]
        for tool, path in images(ref, producers, case, inputs, 42):
            blob = path.read_bytes()
            for name in ["answer", "total", "extra"]:
                require(blob[symbol_position(blob, name)+5] == 2, (tool, case, name))
    for invalid in (4, 5, 0x82):
        blob = bytearray(Path(provider).read_bytes())
        blob[symbol_position(blob, "answer")+5] = invalid
        Path("bad-vis.o").write_bytes(blob)
        run(ref, "-o", "rejected", start, "bad-vis.o", data, failure="visibility")
    run(ref, "-o", "rejected", start, provider, data, data, failure="duplicate definition")
    run(ref, "-o", "rejected", start, provider, failure="unresolved symbol")


def thin_archives(ref, producers):
    lib = Path("thin-libraries")
    lib.mkdir()
    start = assemble("thin-use", """
        .global _start
        _start: call pick; mov %eax,%edi; mov $60,%eax; syscall
    """)
    provider = assemble("thin-provider-with-long-name", """
        .global pick
        .hidden pick
        pick: mov value(%rip),%eax; ret
    """)
    data = assemble("thin-data", ".data; .global value; value: .long 61")
    dormant = assemble("thin-extra", ".data; .global spare; spare: .quad 7")
    thin = lib / "objects.a"
    run("ar", "rcsT", thin, data, dormant, provider)
    run("ar", "rcs", "embedded.a", data, dormant, provider)
    run("ar", "rcsT", lib / "nested.a", "embedded.a")
    run("ar", "rcsT", lib / "single.a", Path(data).absolute())
    run("ar", "rcs", "first.a", provider)
    run("ar", "rcST", lib / "whole.a", data, provider)
    for case, args in [
        ("thin", [start, thin]),
        ("nested", [start, lib / "nested.a"]),
        ("mixed", [start, "--start-group", lib / "single.a", "first.a", "--end-group"]),
        ("carry", [start, thin, dormant]),
        ("whole", [start, "--whole-archive", lib / "whole.a", "--no-whole-archive"]),
    ]:
        images(ref, producers, case, args, 61)
    (lib / "wide.a").write_bytes(sym64(thin))
    for name in ["embedded.a", lib / "nested.a", lib / "wide.a"]:
        out = Path(name).stem + "-normal"
        run(ref, "-o", out, start, name)
        require(Path(out).read_bytes() == Path("static-thin-0").read_bytes(), name)
    # The outer offset points at a header in the thin archive. The
    # separate origin after the colon must identify a real inner header.
    nested = bytearray((lib / "nested.a").read_bytes())
    header = struct.unpack_from(">I", nested, 72)[0]
    colon = nested.index(b":", header, header+16)
    nested[colon+1:header+16] = b"9".ljust(header+15-colon)
    (lib / "bad.a").write_bytes(nested)
    run(ref, "-o", "rejected", start, lib / "bad.a", failure="nested archive origin")
    # Rebuild one external file without updating the thin archive. A size
    # change leaves physical header offsets intact. A changed export must
    # still fail index validation, even for a dormant member.
    assemble("thin-data", ".data; .global value; value: .long 63; .zero 128")
    run(ref, "--check", "static-thin-0", start, thin, failure="image does not satisfy")
    images(ref, producers, "edited-thin", [start, thin], 63)
    raw = thin.read_bytes()
    offset = struct.unpack_from(">I", raw, 72)[0]
    require(raw[offset] == ord("/"), "expected GNU thin member")
    for pos, needle in [
        (75, "thin archive index mismatch"),
        (offset+1, "thin archive name offset"),
        (offset+58, "bad thin archive header"),
    ]:
        bad = bytearray(raw)
        bad[pos] ^= 1
        (lib / "bad.a").write_bytes(bad)
        run(ref, "-o", "rejected", start, lib / "bad.a", failure=needle)
    (lib / "bad.a").write_bytes(raw[:-1])
    run(ref, "-o", "rejected", start, lib / "bad.a", failure="trailing thin archive data")
    run(ref, "-o", "rejected", start, lib / "whole.a", failure="missing thin archive index")
    assemble("thin-extra", ".data; .global changed; changed: .long 8")
    run(ref, "-o", "rejected", start, thin, failure="thin archive index mismatch")
    Path(dormant).unlink()
    run(ref, "-o", "rejected", start, thin, failure="thin-extra.o")
    require(not Path("rejected").exists(), "rejected thin input left an executable")


def compiled(ref, producers, cc):
    start = assemble("cc-start", """
        .global _start
        _start: call answer; mov %eax,%edi; mov $60,%eax; syscall
    """)
    sources = {
        "caller": """
            extern const char *message(void) __attribute__((visibility("hidden")));
            int answer(void) { return message()[1]; }
        """,
        "provider": """
            __attribute__((visibility("protected")))
            const char *message(void) { return "A*"; }
        """,
    }
    for name, source in sources.items():
        run(cc, "-x", "c", "-c", "-O2", "-ffreestanding", "-fno-pie", "-fno-stack-protector",
            "-fno-asynchronous-unwind-tables", "-ffunction-sections", "-fdata-sections",
            "-o", f"{cc}-{name}.o", "-", source=source)
    archive = f"{cc}-static.a"
    run("ar", "rcs", archive, f"{cc}-provider.o", f"{cc}-caller.o")
    for tool, path in images(ref, producers, cc, ["--gc-sections", start, archive], 42):
        data = path.read_bytes()
        require(data[symbol_position(data, "message")+5] == 2, (tool, cc, "lost hidden reference"))


def check_static(ref, producers):
    visibility(ref, producers)
    thin_archives(ref, producers)
    for cc in ["gcc", "clang"]:
        if cc == "gcc" or shutil.which(cc):
            compiled(ref, producers, cc)
    print("Lean static ELF: visibility, thin archive and freestanding compiler links passed")
