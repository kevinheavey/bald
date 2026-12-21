"""Internal visibility and GNU unique object symbols on static x86-64."""

from pathlib import Path
import shutil

from link_reference_sections import stripped
from link_reference_static import images, symbol_position
from link_reference_tools import assemble, require, run, symbols


def internal(ref, producers):
    start = assemble("internal-start", """
        .global _start
        .hidden read_value
        .internal value
        _start: call read_value
                add value(%rip),%eax
                mov %eax,%edi
                mov $60,%eax
                syscall
    """)
    function = assemble("internal-function", """
        .internal read_value
        .global read_value
        read_value: mov $13,%eax; ret
    """)
    data = assemble("internal-data", ".data; .global value; .protected value; value: .long 29")
    run("ar", "rcs", "internal.a", function, data)
    for case, args in [("direct", [start, function, data]), ("lazy", [start, "internal.a"])]:
        for tool, path in images(ref, producers, "internal-" + case, args, 42):
            stripped(ref, path, args)
            blob = path.read_bytes()
            for name in ("read_value", "value"):
                pos = symbol_position(blob, name)
                require(blob[pos+5] == 1, (tool, case, name))
                if tool == ref:
                    for other in (0, 2, 3):
                        damaged = bytearray(blob)
                        damaged[pos+5] = other
                        Path("wrong-internal").write_bytes(damaged)
                        run(ref, "--check", "wrong-internal", *args, failure="image does not satisfy")
                        run(ref, "--audit", "wrong-internal", *args, failure="visibility")
    # The visibility of a losing definition is still a request. Never
    # propagate a request from an archive member that was not selected.
    weak = assemble("internal-weak", ".weak target; .internal target; target: ret")
    strong = assemble("internal-global", ".global target; target: mov $42,%edi; ret")
    use = assemble("internal-use", ".global _start; _start: call target; mov $60,%eax; syscall")
    run("ar", "rcsT", "internal-unused.a", weak)
    for i, (providers, expected) in enumerate([([strong, "internal-unused.a"], 0), ([weak, strong], 1)]):
        args = ["--gc-sections", use, *providers]
        for tool, path in images(ref, producers, f"internal-tie-{i}", args, 42):
            blob = path.read_bytes()
            require(blob[symbol_position(blob, "target")+5] == expected, (tool, providers))


def check_unique(ref, path, args, name):
    data = path.read_bytes()
    pos = symbol_position(data, name)
    require(data[7] == 3 and data[pos+4] == 0xa1, (path, name, data[7], data[pos+4]))
    for off, value, reason in [(7, 0, "GNU OS ABI"), (pos+4, 0x11, "binding"),
                               (pos+4, 0xa2, "GNU unique symbol type")]:
        broken = bytearray(data)
        broken[off] = value
        Path("wrong-unique").write_bytes(broken)
        run(ref, "--check", "wrong-unique", *args, failure="image does not satisfy")
        run(ref, "--audit", "wrong-unique", *args, failure=reason)


def unique(ref, producers):
    start = assemble("unique-start", """
        .global _start
        _start: mov answer(%rip),%edi
                mov $60,%eax
                syscall
    """)
    definition = assemble("unique-object", """
        .data
        .global answer
        .type answer,@gnu_unique_object
        .size answer,4
        answer: .long 42
    """)
    run("ar", "rcs", "unique.a", definition)
    args = [start, "unique.a"]
    for tool, path in images(ref, producers, "unique", args, 42):
        stripped(ref, path, args)
        if tool == ref:
            check_unique(ref, path, args, "answer")
    # GNU ld treats a unique definition like a strong definition
    # here. LLD keeps the first weak definition in this particular tie.
    weak = assemble("unique-weak", ".data; .weak answer; answer: .long 8")
    images(ref, ["ld.bfd"], "unique-after-weak", ["--gc-sections", start, weak, definition], 42)
    run(ref, "-o", "duplicate-unique", start, definition, definition, failure="duplicate definition")
    standalone = assemble("unique-unused", ".global _start; _start: mov $60,%eax; xor %edi,%edi; syscall")
    run(ref, "-o", "unused-unique", "--gc-sections", standalone, definition)
    unused = Path("unused-unique")
    require(unused.read_bytes()[7] == 0 and "answer" not in symbols(unused), unused)
    for obj, info in [(start, 0xa1), (definition, 0xa2), (definition, 0xb1)]:
        bad = bytearray(Path(obj).read_bytes())
        bad[symbol_position(bad, "answer")+4] = info
        Path("bad-binding.o").write_bytes(bad)
        run(ref, "-o", "duplicate-unique", start, "bad-binding.o", failure="unsupported external")
    require(not Path("duplicate-unique").exists(), "invalid GNU binding left an image")


def inline_variable(ref, producers):
    start = assemble("inline-start", """
        .global _start
        _start: call bump
                call fetch
                mov %eax,%edi
                mov $60,%eax
                syscall
    """)
    objects = []
    for name, code in [("bump", "void bump() { ++counter; }"), ("fetch", "int fetch() { return counter; }")]:
        obj = f"inline-{name}.o"
        run("g++", "-x", "c++", "-std=c++17", "-ffreestanding", "-O2", "-fno-pic",
            "-fno-exceptions", "-fno-unwind-tables", "-fno-asynchronous-unwind-tables",
            "-c", "-o", obj, "-", source='inline int counter = 41; extern "C" ' + code)
        objects.append(obj)
    run("ar", "rcsT", "inline.a", *reversed(objects))
    for label, inputs in [("regular", objects), ("thin", ["inline.a"])]:
        args = ["--gc-sections", start, *inputs]
        for tool, path in images(ref, producers, "inline-" + label, args, 42):
            stripped(ref, path, args)
            data = path.read_bytes()
            require(data[symbol_position(data, "counter")+4] == 0xa1, (tool, path))
            if tool == ref:
                check_unique(ref, path, args, "counter")


def check_bindings(ref, producers):
    internal(ref, producers)
    unique(ref, producers)
    if shutil.which("g++"):
        inline_variable(ref, producers)
    print("Internal visibility, GNU unique archive providers and C++ inline variables passed")
