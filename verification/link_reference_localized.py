"""objcopy can localize a definition without clearing its visibility tag."""

from pathlib import Path

from link_reference_sections import stripped
from link_reference_static import images, symbol_position, symbol_positions
from link_reference_tools import assemble, require, run


def localize(name, tag, source, *names):
    original = assemble(name, source)
    target = Path(name + "-local.o")
    args = ["--localize-hidden"] if tag != 3 else ["--localize-symbol=" + n for n in names]
    run("objcopy", *args, original, target)
    data = target.read_bytes()
    for symbol in names:
        pos = symbol_position(data, symbol)
        require(data[pos+4] < 16 and data[pos+5] == tag, (target, symbol))
    return target


def reject_tag(ref, blob, inputs, positions, tag, message):
    bad = bytearray(blob)
    for pos in positions:
        bad[pos+5] = tag
    Path("wrong-local").write_bytes(bad)
    run(ref, "--audit", "wrong-local", *inputs, failure=message)


def functions(ref, producers):
    start = assemble("localized-start", """
        .globl _start, helper
        _start: call invoke
                mov %eax,%edi
                call helper
                mov $60,%eax
                syscall
        helper: add $3,%edi; ret
    """)
    for tag, visibility in enumerate(["internal", "hidden", "protected"], 1):
        member = localize("localized-" + visibility, tag, f"""
            .globl helper, invoke, private_abs
            .{visibility} helper, private_abs
            .type helper,@function
            .set private_abs,39
            invoke: call helper; ret
            helper: mov $private_abs,%eax; ret
        """, "helper", "private_abs")
        archive = str(member) + ".a"
        run("ar", "rcs", archive, member)
        for case, args in [("direct", [start, member]), ("archive", ["--gc-sections", start, archive])]:
            for tool, path in images(ref, producers, "local-" + case + visibility, args, 42):
                stripped(ref, path, args)
                blob = path.read_bytes()
                local, external = sorted(symbol_positions(blob, "helper"))
                expected = tag if tool == "ld.bfd" else 0
                require(blob[local+4] == 2 and blob[local+5] == expected, (tool, case, visibility))
                require(blob[external+4] == 16 and blob[external+5] == 0, "local changed global")
                if case == "direct":
                    absolute = symbol_position(blob, "private_abs")
                    require(blob[absolute+5] == expected, (tool, "local absolute"))
                    for pos in (local, absolute):
                        reject_tag(ref, blob, args, [pos], 1 + tag % 3, "visibility")
        for name in ("helper", "private_abs"):
            bad = bytearray(member.read_bytes())
            bad[symbol_position(bad, name)+5] |= 4
            Path("invalid-local.o").write_bytes(bad)
            run(ref, "-o", "rejected", start, "invalid-local.o", failure="unsupported local")


def repeated(ref, producers):
    start = assemble("localized-both", """
        .globl _start
        _start: xor %edi,%edi; call one; call two; mov $60,%eax; syscall
    """)
    args = [start]
    for tag, (label, visibility) in enumerate([("one", "internal"), ("two", "hidden")], 1):
        args.append(localize("private-" + label, tag, f"""
            .globl {label}, routine, value, private_abs
            .{visibility} routine, value, private_abs
            .set private_abs,13
            {label}: call routine; ret
            routine: add value(%rip),%edi; ret
            .section .rodata.cst4,"aM",@progbits,4
            .balign 4
            .globl constant_{label}
            constant_{label}:
            value: .long 21
        """, "routine", "value", "private_abs"))
    for _, path in images(ref, producers, "local-repeated", args, 42):
        blob = path.read_bytes()
        functions = symbol_positions(blob, "routine")
        values = symbol_positions(blob, "value")
        constants = symbol_positions(blob, "private_abs")
        require(len(functions) == len(values) == len(constants) == 2, path)
        reject_tag(ref, blob, args, constants, 2, "absolute definition or visibility")
        reject_tag(ref, blob, args, functions, 2, "misplaced local")
        reject_tag(ref, blob, args, values, 2, "misplaced mergeable local")


def check_localized(ref, producers):
    functions(ref, producers)
    repeated(ref, producers)
    print("Localized visibility, same-name globals and repeated local labels passed")
