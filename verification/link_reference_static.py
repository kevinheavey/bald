"""Static ELF symbol resolution across regular files and archives."""

from pathlib import Path
import shutil
import struct

from link_reference_tools import assemble, execute, require, run, symbol_table


def symbol_position(data, name):
    offset, length, strings = symbol_table(data)
    positions = []
    for pos in range(offset, offset+length, 24):
        start = strings + struct.unpack_from("<I", data, pos)[0]
        if data[start:data.index(0, start)] == name.encode():
            positions.append(pos)
    require(len(positions) == 1, (name, positions))
    return positions[0]


def images(ref, producers, case, inputs, code):
    for index, tool in enumerate([ref, *producers]):
        path = Path(f"static-{case}-{index}")
        if tool == ref:
            run(ref, "-o", path, *inputs)
            run(ref, "--check", path, *inputs)
        else:
            mode = [] if tool == "ld.bfd" else ["--no-incremental"]
            run(tool, *mode, "-static", "--build-id=none", "-o", path, *inputs)
        execute(path, code)
        run(ref, "--audit", path, *inputs)
        yield tool, path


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
        inputs = ["--gc-sections", "--defsym=extra=3", main, *defs]
        for tool, path in images(ref, producers, case, inputs, 42):
            blob = path.read_bytes()
            for name in ["answer", "total", "extra"]:
                require(blob[symbol_position(blob, name)+5] == 2, (tool, case, name))
    for invalid in (1, 4, 0x82):
        blob = bytearray(Path(provider).read_bytes())
        blob[symbol_position(blob, "answer")+5] = invalid
        Path("bad-vis.o").write_bytes(blob)
        run(ref, "-o", "rejected", start, "bad-vis.o", data, failure="visibility")
    run(ref, "-o", "rejected", start, provider, data, data, failure="duplicate definition")
    run(ref, "-o", "rejected", start, provider, failure="unresolved symbol")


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
    for cc in ["gcc", "clang"]:
        if cc == "gcc" or shutil.which(cc):
            compiled(ref, producers, cc)
    print("Lean static ELF: visibility and freestanding compiler links passed")
