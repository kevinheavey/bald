"""Rebuild dynamic output trees after edits and compare each real repair with Lean."""
import argparse
from contextlib import chdir
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

from link_dynamic import sections
from link_dynamic_pointers import CHECK as POINTER_CHECK, ROOT as POINTERS
from link_dynamic_versions import PROVIDER
from link_dynamic_capture import Options, Project, probe, soname
from link_reference_tools import require, run


def function(name, body, *, weak=False):
    return f"""
.text
.{("weak" if weak else "globl")} {name}
.type {name},@function
{name}:
.cfi_startproc
{body}
.cfi_endproc
.size {name},.-{name}
"""


def leaf(value, spare=42, weak=False):
    return (function("inc", f"lea {value}(%rdi),%rax\nret", weak=weak)
            + function("twice", "mov %rdi,%rax\nadd %rdi,%rax\nret")
            + function("unused", f"mov ${spare},%eax\nret"))


def calls(seed, names):
    body = f"mov ${seed},%edi\n"
    for name in names:
        operand = f"*{name[1:]}@GOTPCREL(%rip)" if name.startswith("*") else name + "@PLT"
        body += f"call {operand}\nmov %eax,%edi\n"
    return function("_start", body+"mov $60,%eax\nsyscall")


def direct(p):
    initial = p.step(1, "provider", leaf(5), routes=("full",))
    p.step(1, "provider", leaf(5), routes=("null",))
    patch = p.step(1, "provider", leaf(5, 43), routes=("patch",))
    original = ("inc", "twice", "inc")
    redirected = ("twice", "inc", "twice")
    args = dict(libs=(1,))
    start = p.step(0, "consumer", calls(3, original), **args, expect=21, routes=("full",))
    p.step(0, "consumer", calls(3, original), **args, expect=21, routes=("null",))
    p.step(0, "consumer", calls(7, original), **args, expect=29, routes=("patch",))
    moved = p.step(0, "consumer", calls(7, redirected), **args, expect=38, routes=("replace",))
    fail = p.step(0, "consumer", calls(7, ("absent",)), **args, reject="undefined symbol")
    p.step(0, "consumer", calls(7, ("absent",)), **args, reject="undefined symbol")
    p.step(0, "consumer", calls(7, redirected), **args, expect=38)
    return initial, patch, start, moved, fail


def transitive(p):
    bridge = function("bridge", "sub $8,%rsp\ncall inc@PLT\nadd $8,%rsp\nret")
    options = Options(path="$ORIGIN")
    p.step(3, "consumer", bridge, libs=(1,), options=options)
    app = calls(11, ("bridge",))
    args = dict(libs=(3,), runtime=(1,), options=options)
    old = p.step(0, "nested", app, **args, expect=16)
    p.step(1, "provider", leaf(8, 43), routes=("patch",))
    changed = p.step(0, "nested", app, **args, expect=19, routes=("null",))
    for name in ("warm", "fresh"):
        require((old / name).read_bytes() == (changed / name).read_bytes(),
                "transitive edit changed the caller")
    p.step(3, "consumer", bridge, libs=(1,), options=options)
    return old, changed


def chain(p):
    # Four wrappers exercise two tail jumps and two reserved-stack
    # calls via GOT and PLT. Only the last provider is edited.
    options = Options(path="$ORIGIN")
    deps = (3, 1)
    for dst, name, body in [
        (9, "through", "sub $8,%rsp\ncall *bridge@GOTPCREL(%rip)\nadd $8,%rsp\nret"),
        (10, "skip", "jmp through@PLT"),
        (11, "pass", "jmp *skip@GOTPCREL(%rip)"),
    ]:
        p.step(dst, "relay", function(name, body), libs=deps[:1],
               runtime=deps[1:], options=options)
        deps = (dst, *deps)
    src = calls(2, ("pass", "*pass", "pass"))
    args = dict(libs=deps[:1], runtime=deps[1:], options=options)
    first = p.step(0, "nested", src, expect=26, **args)
    p.step(1, "provider", leaf(10, 43), routes=("patch",))
    last = p.step(0, "nested", src, expect=32, routes=("null",), **args)
    for name in ("warm", "fresh"):
        require((first / name).read_bytes() == (last / name).read_bytes(),
                "tail-call dependency edit changed the caller")


def interposition(p):
    override = function("inc", "lea 16(%rdi),%rax\nret")
    definition = function("inc", "lea 3(%rdi),%rax\nret", weak=True)
    bridge = function("bridge", "sub $8,%rsp\ncall inc@PLT\nadd $8,%rsp\nret")
    p.step(7, "provider", override)
    for symbolic in ("", "-Bsymbolic-functions", "-Bsymbolic", ""):
        dso = p.step(8, "scope", bridge, options=Options(symbolic=symbolic), more=(definition,))
        app = p.step(0, "nested", calls(7, ("bridge",)), libs=(7, 8), expect=10 if symbolic else 23)
        if symbolic == "-Bsymbolic-functions":
            local = dso, app
    # A failed replacement of the overriding DSO must preserve its
    # earlier body for the following identical executable command.
    p.step(7, "provider", override, more=(override,), reject="duplicate symbol")
    p.step(0, "nested", calls(7, ("bridge",)), libs=(7, 8), expect=23, routes=("null",))
    return local


def order(p):
    # A later strong definition does not preempt an earlier weak provider
    # in the loader's default breadth-first search order.
    call = calls(7, ("inc",))
    p.step(2, "provider", leaf(19))
    for weak, value in [(True, 5), (False, 7), (True, 6)]:
        p.step(1, "provider", leaf(value, weak=weak))
        for first, needed in product((1, 2), (True, False)):
            libs = (first, 3-first)
            if needed:
                libs = ("--as-needed", *libs)
            p.step(0, "consumer", call, libs=libs, expect=7+(value if first == 1 else 19))


def matrix(p):
    p.step(1, "provider", leaf(5))
    for now, relro, style in product((False, True), (False, True), ("gnu", "both", "sysv")):
        options = Options(now=now, relro=relro, style=style, new_dtags=not now, path="$ORIGIN")
        args = dict(options=options, libs=(1,))
        p.step(0, "consumer", calls(9, ("inc", "*twice")), **args, expect=28)
        p.step(0, "consumer", calls(13, ("inc", "*twice")), **args, expect=36, routes=("patch",))
        p.step(0, "consumer", calls(13, ("*twice", "inc")), **args, expect=31)
    p.step(0, "consumer", calls(13, ("*inc", "inc", "*inc", "inc")), libs=(1,), expect=33)


def versions(p):
    previous = function("previous", "mov %rdi,%rax\nadd %rdi,%rax\nret")
    body = function("current", "lea 4(%rdi),%rax\nret")
    for tag in ("API_1", "OLD", "API_1"):
        script = f"{tag} {{}}; API_2 {{}} {tag};\n"
        options = Options(script=script)
        src = previous+body+f".symver previous,op@{tag},remove\n.symver current,op@@API_2,remove\n"
        p.step(4, "provider", src, options=options)
        for name, value in (("op", 25), ("previous", 38), ("*current", 25)):
            alias = f".symver previous,op@{tag}\n.symver current,op@API_2\n"
            p.step(0, "consumer", calls(17, (name, "op"))+alias, libs=(4,), expect=value)


def inspect_pointers(shift, literal):
    # Check each group's loaded addresses, selected versions, weak
    # null, BSS and plain bytes both before and after calling the DSO.
    check = POINTER_CHECK.replace("b[0]+1", f"b[0]+{shift}")
    check = check.replace("bytes(range(1,9))", repr(bytes([1, 2, 3, 4, 5, 6, 7, literal])))
    return lambda path: run(sys.executable, "-c", check, path)


def pointers(p):
    versions = Options(script="API_1 {}; API_2 {} API_1;\n")
    p.step(5, "provider", PROVIDER, options=versions)
    patch = None
    for pack in (False, True):
        opts = Options(pack=pack, relro=True, path="$ORIGIN")
        args = dict(libs=(5,), options=opts)
        for shift, literal in [(1, 8), (1, 9), (1, 9), (2, 9), (1, 8)]:
            src = POINTERS.replace("bytes+1,", f"bytes+{shift},").replace("0x0807", f"0x0{literal}07")
            snap = p.step(6, "pointers", src, load=inspect_pointers(shift, literal), **args)
            if pack and (snap / "obs-patch-plan").exists():
                patch = snap
            for path in (snap / "warm", snap / "fresh"):
                require((".relr.dyn" in sections(path.read_bytes())) == pack, "wrong packing")
    require(patch, "missing protected data write")
    return patch


def replay(tool, records, failure=None):
    result = subprocess.run([tool], input="\n".join(records)+"\n", text=True,
                            capture_output=True, timeout=300)
    if failure:
        require(result.returncode > 0 and failure in result.stderr, (failure, result))
    else:
        require(result.returncode == 0, result)
        print(result.stdout, end="")


def changed_leaf(tool, records, dso, app):
    # Keep the full publication and both subsequent input captures in
    # sync. Only execution through the direct local edge can distinguish
    # these bytes on the next call. Scope and lookup order are unchanged.
    files = [dso / "warm", app / "inputs/lib8.so", app / "obs-unit-2"]
    original = files[0].read_bytes()
    require(all(path.read_bytes() == original for path in files), "different provider inputs")
    body = bytes.fromhex("48 8d 47 03 c3")
    require(original.count(body) == 1, "ambiguous local definition")
    changed = original.replace(body, bytes.fromhex("48 8d 47 04 c3"))
    try:
        for path in files:
            path.write_bytes(changed)
        replay(tool, records[:int(app.name)+1], f"{app}: different nested call trace or exit status")
    finally:
        for path in files:
            path.write_bytes(original)


def controls(tool, records, direct_files, indirect, data):
    initial, patch, start, moved, rejected = direct_files
    old, changed = indirect

    def tamper(snap, path, change, message):
        file = snap / path
        saved = file.read_bytes()
        modified = change(saved)
        require(saved != modified, "ineffective control")
        try:
            file.write_bytes(modified)
            replay(tool, records[:int(snap.name)+1], message)
        finally:
            file.write_bytes(saved)

    # Restore an old immediate in the plan *only*. The unused export
    # never appears on a caller trace. It still has to match a fresh link.
    tamper(patch, "obs-patch-plan", lambda b: b.replace(b"\xb8+\0\0\0\xc3", b"\xb8*\0\0\0\xc3"),
           "exported function bodies differ")
    tamper(patch, "warm", lambda _: (initial / "warm").read_bytes(), "dynamic publication differs")
    tamper(start, "inputs/lib1.so", lambda _: (initial / "warm").read_bytes(), "stale input DSO")
    tamper(start, "obs-unit-1", lambda b: b[1:], "dynamic input bytes differ from driver snapshots")
    tamper(patch, "obs-unit-0", lambda b: b[:-1], "dynamic input bytes differ from driver snapshots")
    tamper(start, "observed", lambda b: b.replace(b" Gnu ", b" Both "),
           "unrecognized dynamic call sequence")
    tamper(start, "observed", lambda b: b.replace(b"--hash-style=gnu", b"--hash-style=both")
           .replace(b" Gnu ", b" Both "), "binding, hash, RELRO or RELR settings differ")
    tamper(moved, "obs-stores-queue", lambda b: b+b"x", "trailing write")
    tamper(rejected, "before", lambda b: b[:-1], "inconsistent dynamic refusal")
    tamper(rejected, "observed", lambda b: b.replace(b"rollback ok", b"rollback err"),
           "unrecognized dynamic call sequence")
    tamper(changed, "inputs/lib1.so", lambda _: (old / "inputs/lib1.so").read_bytes(),
           "stale input DSO")
    prefix = records[:int(changed.name)+1]
    prefix[-1] = prefix[-1].replace("nested-19", "nested-16")
    replay(tool, prefix, "different nested call trace or exit status")
    prefix = records[:int(start.name)+1]
    prefix[-1] = prefix[-1].replace("exit-21", "nested-21")
    replay(tool, prefix, "expected an executed intermediate call")
    # Permit copying eight bytes of unrelocated input over a packed
    # relative pointer. This is still a well-formed protected interval.
    def expose(plan):
        require(plan[-16:] == bytes(8)+(64).to_bytes(8, "little"), "wrong pointer window")
        return plan[:-16]+(8).to_bytes(8, "little")+plan[-8:]

    tamper(data, "obs-patch-plan", expose, "different data, pointer target or placement")
    prefix = records[:int(start.name)+1]
    prefix[-1] = prefix[-1].replace("exit-21", "exit-20")
    replay(tool, prefix, "different call trace or exit status")


def history(p, tool):
    first = direct(p)
    indirect = transitive(p)
    chain(p)
    data = pointers(p)
    order(p)
    local = interposition(p)
    matrix(p)
    versions(p)
    controls(tool, p.records, first, indirect, data)
    changed_leaf(tool, p.records, *local)
    replay(tool, p.records)
    check_repaired(p)
    apps = sum(dst == 0 for dst in p.destinations.values())
    print(f"Compared {len(p.records)} dynamic edits, {apps} executable revisions, "
          f"16 negative controls, routes {dict(p.routes)}.")


def check_repaired(p):
    # Execute the Lean writer's files in a separate tree, publishing
    # them in the original order so every executable sees its own DSOs.
    repaired = p.root / "repaired"
    repaired.mkdir()
    with chdir(repaired):
        for snap, dst in p.destinations.items():
            out = Path(soname(dst) if dst else "app")
            out.write_bytes((snap / "repaired").read_bytes())
            if not dst:
                out.chmod(0o755)
            p.actions[snap](out.name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--linker", required=True, type=Path)
    parser.add_argument("--replay", required=True, type=Path)
    parser.add_argument("--tls-replay", type=Path)
    parser.add_argument("--guard-replay", type=Path)
    parser.add_argument("--client-replay", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory).resolve()
        project = Project(root, args.linker.resolve(strict=True), probe(root),
                          args.reference.resolve(strict=True))
        history(project, args.replay.resolve(strict=True))
        guard = args.guard_replay.resolve(strict=True) if args.guard_replay else None
        if guard:
            import link_guard_dynamic
            link_guard_dynamic.history(project, guard, "ordinary")
        import link_read_project
        values = root / "scalars"
        values.mkdir()
        reader = Project(values, project.bald, project.observer, project.ref)
        link_read_project.history(reader, args.replay.resolve(strict=True), replay, check_repaired)
        if guard:
            link_guard_dynamic.history(reader, guard, "scalars")
        import link_mutation_project
        cells = root / "mutable"
        cells.mkdir()
        writer = Project(cells, project.bald, project.observer, project.ref)
        link_mutation_project.history(writer, args.replay.resolve(strict=True), replay, check_repaired)
        if guard:
            link_guard_dynamic.history(writer, guard, "mutable")
        if args.client_replay:
            import link_client_imports
            import link_client_project
            import link_client_startup
            drivers = [("clients", link_client_project), ("imports", link_client_imports),
                       ("startup", link_client_startup)]
            for name, driver in drivers:
                clients = root / name
                clients.mkdir()
                library = Project(clients, project.bald, project.observer, project.ref)
                driver.history(library, args.client_replay.resolve(strict=True))
        if args.tls_replay:
            import link_tls_project
            tls = root / "tls"
            tls.mkdir()
            linked = Project(tls, project.bald, project.observer, project.ref)
            link_tls_project.history(linked, args.tls_replay.resolve(strict=True), replay, check_repaired)
            if guard:
                link_guard_dynamic.history(linked, guard, "tls")


if __name__ == "__main__":
    main()
