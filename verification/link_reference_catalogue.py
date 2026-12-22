"""Use a library containing unrelated TLS, IFUNC and executable-stack requests."""

from pathlib import Path

from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import assemble, execute, require, run, symbols


def check_catalogue(ref, producers):
    start = assemble("catalogue-main", """
        .globl _start
        _start: call answer; mov %eax,%edi; mov $60,%eax; syscall
    """)
    answer = assemble("catalogue-answer", ".globl answer; answer: mov $42,%eax; ret")
    tail = assemble("catalogue-tail", ".globl last; last: ret")
    tls = assemble("catalogue-tls", """
        .section .tdata,"awT",@progbits
        .globl current
        .type current,@tls_object
        .size current,4
        current: .long 12
    """)
    ifunc = assemble("catalogue-ifunc", """
        .globl dispatch
        .type dispatch,@gnu_indirect_function
        dispatch: lea impl(%rip),%rax; ret
        .size dispatch,.-dispatch
        impl: mov $7,%eax; ret
    """)
    stack = "catalogue-stack.o"
    run("as", "--64", "-o", stack, source="""
        .globl trampoline
        trampoline: ret
        .section .note.GNU-stack,"x",@progbits
    """)
    mixed = assemble("catalogue-mixed", """
        .globl fetch
        fetch: mov %fs:other_tls@tpoff,%eax; ret
        .weak other_tls
        .hidden other_tls
        .type other_tls,@tls_object
    """)
    caller = assemble("catalogue-caller", """
        .globl _start
        _start: call pointer; mov (%rax),%edi; mov $60,%eax; syscall
    """)
    got = assemble("catalogue-got", """
        .globl pointer
        pointer: pushq result@GOTPCREL(%rip); pop %rax; ret
        .data
        .globl result
        result: .long 42
    """)
    for name, mode in [("ordinary", "rcs"), ("thin", "rcsT")]:
        path = "catalogue-" + name + ".a"
        run("ar", mode, path, tls, ifunc, stack, mixed, answer)
        for label, inputs in [
            ("lazy", [start, path]),
            ("group", [start, "--start-group", path, "--end-group", tail]),
            ("gc", ["--gc-sections", start, path]),
        ]:
            for _, out in images(ref, producers, f"catalogue-{name}-{label}", inputs, 42):
                table = symbols(out)
                require("answer" in table and
                        all(x not in table for x in ["current", "dispatch", "trampoline", "fetch"]), out)
                if label == "lazy":
                    stripped(ref, out, inputs)
        # A selected TLS declaration activates the existing runtime reader
        # even if a different member defines an unsupported resolver.
        for label, stages in [("lazy", [path]), ("group", ["--start-group", path, "--end-group", tail])]:
            args = ["-u", "current", start, *stages]
            for _, out in images(ref, producers, f"tls-{name}-{label}", args, 42):
                require("current" in symbols(out) and " TLS " in run("readelf", "-lW", out), out)
        both = f"catalogue-got-{name}.a"
        run("ar", mode, both, tls, ifunc, got, answer)
        # Either profile must work with the unused member of the other kind.
        for selected, dormant in [("pointer", "current"), ("current", "pointer")]:
            args = [caller, both] if selected == "pointer" else ["-u", selected, start, both]
            for _, out in images(ref, producers, f"feature-{name}-{selected}", args, 42):
                table = symbols(out)
                require(selected in table and dormant not in table, out)
        for symbol, msg in [
            ("trampoline", "unsupported stack request"),
        ]:
            for stages in [[path], ["--start-group", path, "--end-group", tail]]:
                run(ref, "-o", "bad-catalogue", "-u", symbol, start, *stages, failure=msg)
                require(not Path("bad-catalogue").exists(), (symbol, "loaded unsupported member"))
        # Selecting the resolver or the undefined weak TLS name is valid.
        for symbol in ("dispatch", "fetch"):
            for n, stages in enumerate([[path], ["--start-group", path, "--end-group", tail]]):
                out = Path(f"catalogue-{name}-{symbol}-{n}")
                run(ref, "-o", out, "-u", symbol, start, *stages)
                execute(out, 42)
                require(symbol in symbols(out), (symbol, "missing selected member"))
        run(ref, "-o", "bad-catalogue", start, "--whole-archive", path, "--no-whole-archive",
            failure="unsupported stack request")
        original = bytearray(Path(path).read_bytes())
        for key in [b"current\0", b"dispatch\0"]:
            data = original.copy()
            data[data.index(key, 68, 68+int(data[56:66]))] ^= 1
            Path("stale-catalogue.a").write_bytes(data)
            run(ref, "-o", "bad-catalogue", start, "stale-catalogue.a", failure="index mismatch")
    print("Archive selection with GOT, TLS, IFUNC and executable-stack requests passed")
