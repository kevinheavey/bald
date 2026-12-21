"""Follow a GC root across changes to a member with no symbol table."""

from contextlib import chdir
from pathlib import Path
import struct

from link_history import History, install
from link_reference_anonymous import rows
from link_reference_tools import assemble, execute, require, run, symbols
from link_repair_cli import History as Repair


def anonymous(work, linker, ref):
    h = History(work, linker, None, prefix=())
    with chdir(work):
        packets(h, ref)


def packets(h, ref):
    entry = assemble("entry", """
        .globl _start
        _start:
            lea __start_packets(%rip),%rax
            lea __stop_packets(%rip),%rcx
            mov (%rax),%edi
            add -4(%rcx),%edi
            sub %rax,%rcx
            add %ecx,%edi
            mov $60,%eax
            syscall
    """)
    archive, member = Path("packets.a"), Path("data.o")
    repair = Repair(ref)
    args = ["--gc-sections", entry, "--whole-archive", archive]
    # Archive mode, first word, interior byte count, last word, expected warm path.
    cases = [
        ("rcsD", 3, 0, 4, None),
        ("rcsD", 5, 0, 8, "patch"),
        ("rcsD", 5, 0, 8, "null"),
        ("rcsDT", 6, 0, 8, None),
        ("rcsDT", 7, 0, 9, "patch"),
        ("rcsDT", 7, 48, 10, None),
        ("rcsDT", 7, 48, 10, "null"),
        ("rcsDT", 7, 8192, 10, None),
        ("rcsDT", 5, 0, 8, None),
        ("rcsD", 3, 0, 4, None),
    ]
    last = previous = None
    for mode, first, pad, end, route in cases:
        source = f'.section packets,"a"; .balign 4; .long {first}; .fill {pad},1,0; .long {end}'
        obj = Path(assemble("item", source)).read_bytes()
        require(all(struct.unpack_from("<I", obj, p+4)[0] != 2 for p in rows(obj)), "unexpected symtab")
        install(member, obj)
        if mode != previous or (mode == "rcsD" and obj != last):
            archive.unlink(missing_ok=True)
            run("ar", mode, archive, member)
            frozen = archive.read_bytes()
        else:
            require(frozen == archive.read_bytes(), "external edit changed thin archive")
        if route == "patch":
            run(ref, "--audit", h.out, *args, failure="observed bytes")
        expected = (first + pad + 8 + end) % 256
        fresh = h.work / "fresh"
        fresh.unlink(missing_ok=True)
        for warm, path in [(False, fresh), (True, h.out)]:
            result = h.invoke(args, warm)
            require(result.returncode == 0, result.stderr)
            if warm and route:
                require(f"bald: {route}-link:" in result.stderr, result.stderr)
            run(ref, "--audit", path, *args)
            table = symbols(path)
            require(table["__stop_packets"][0] - table["__start_packets"][0] == pad + 8, path)
            execute(path, expected)
        execute(repair.edit(args, same=last == obj), expected)
        if route == "patch":
            # Ordinary archive search cannot satisfy a boundary reference.
            dormant = ["--gc-sections", entry, archive]
            before = h.out.read_bytes()
            for warm in [False, True]:
                result = h.invoke(dormant, warm)
                require(result.returncode > 0 and "undefined" in result.stderr, result.stderr)
            require(before == h.out.read_bytes(), "failed extraction lost prior publication")
            repair.reject(dormant, "unresolved symbol")
        previous, last = mode, obj
    repair.report("symbol-free archive edits")
