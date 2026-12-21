"""Check sparse ELF repair across ordinary, TLS and libc output profiles."""
from contextlib import chdir
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from link_dynamic_tls_local import SOURCE as LOCAL
from link_dynamic_tls_use import SOURCE as CONSUMER, PROBE
from link_dynamic_tls_objects import compile_objects
from link_libc import ARGS as LIBC, exercise
from link_libc_tls_imports import build as tls_executable
from link_reference_tools import require, run


def compile_c(name, code, *flags):
    run("gcc", "-O2", "-fasynchronous-unwind-tables", *flags, "-x", "c", "-c",
        "-o", name + ".o", "-", source=code)


def shared(name):
    return ["-shared", "-soname", name + ".so", name + ".o"]


def check(ref):
    prior = Path("previous")
    prior.write_bytes(b"arbitrary old file" * 2048)
    fresh = Path("new")
    repaired = Path("repaired")
    changes = []
    nulls = 0

    def edit(args, *, same=False, execute=False):
        nonlocal nulls
        old = prior.read_bytes()
        run(ref, "-o", fresh, *args)
        report = run(ref, "--repair", prior, "-o", repaired, *args)
        require(prior.read_bytes() == old, "repair overwrote old publication")
        require(repaired.read_bytes() == fresh.read_bytes(), f"stale repair for {args}")
        run(ref, "--check", repaired, *args)
        m = re.fullmatch(r"Repaired (\d+) -> (\d+) bytes with (\d+) stores\.\n", report)
        require(m and tuple(map(int, m.groups()[:2])) == (len(old), fresh.stat().st_size), report)
        require((int(m[3]) == 0) == same, (args, report))
        if execute:
            run("./repaired")
        changes.append(fresh.stat().st_size - len(old))
        nulls += same
        repaired.replace(prior)
        fresh.unlink()

    def reject(args, reason):
        before = prior.read_bytes()
        results = []
        for option in ([], ["--repair", prior]):
            p = subprocess.run([ref, *option, "-o", fresh, *args], text=True,
                               capture_output=True, timeout=60)
            require(p.returncode > 0 and reason in p.stderr, (p.stderr, args))
            require(not fresh.exists() and prior.read_bytes() == before, "published on failure")
            results.append(p.stderr)
        require(results[0] == results[1], "different repair diagnostic")

    compile_c("lib", "int value(void) { return 42; }", "-fPIC")
    edit(shared("lib"))
    edit(shared("lib"), same=True)
    for style in ("sysv", "gnu", "both"):
        edit(["--hash-style=" + style, "-z", "relro", *shared("lib")])
    compile_c("vars", "__thread int x=37; __thread int y __attribute__((aligned(64)));", "-fPIC")
    edit(shared("vars"))
    edit(shared("vars"), same=True)
    Path("vars.so").write_bytes(prior.read_bytes())
    old = None
    for flag in ("-mtls-dialect=gnu", "-ftls-model=initial-exec", "-mtls-dialect=gnu2"):
        compile_c("reader", CONSUMER, "-fPIC", flag)
        args = ["-z", "now", *shared("reader"), "vars.so"]
        edit(args)
        reject(shared("reader"), "unresolved TLS")
        edit(args, same=True)
        old = prior.read_bytes()
    # Changing only the TLS initializer cannot alter this reader's code.
    # Revalidate its dependencies even though it needs zero stores.
    compile_c("vars", "__thread int x=91; __thread int y __attribute__((aligned(64)));", "-fPIC")
    Path("vars.so").unlink()
    run(ref, "-o", "vars.so", *shared("vars"))
    edit(args, same=True)
    require(prior.read_bytes() == old, "provider data changed loader-independent code")
    # Interleave GD, IE and TLSDESC with callbacks, a PLT call, a GOT
    # pointer and frame records. Change both input order and RELR packing.
    compile_objects("gcc")
    objects = ["ordinary.o", "gd.o", "ie.o", "desc.o"]
    for packed in (False, True):
        opts = ["-z", "relro"]
        if packed:
            opts += ["-z", "pack-relative-relocs"]
        args = [*opts, "-shared", "-soname", "mixed.so", *objects, "vars.so"]
        edit(args)
        edit(args, same=True)
        run("env", f"LD_LIBRARY_PATH={Path.cwd()}", sys.executable, "-c", PROBE,
            prior.resolve(), "91", "1")
        objects.reverse()
    for value in (41, 73, 0):
        compile_c("local", LOCAL, "-fPIC", "-ftls-model=local-dynamic", "-DFIRST=0",
                  f"-DVALUE={value}", "-DCOUNT=0")
        edit(shared("local"))
    edit(shared("local"), same=True)
    compile_c("main", "int main(void) { return 0; }", "-fPIE")
    edit([*LIBC, "main.o"], execute=True)
    edit(["-z", "now", *LIBC, "main.o"], execute=True)
    edit(["-z", "now", *LIBC, "main.o"], same=True, execute=True)
    for name, decl in [("x", "int x = 37;"), ("y", "int y __attribute__((aligned(128)));")]:
        compile_c(name, "__thread "+decl, "-fPIC")
        edit(shared(name))
        Path(name+".so").write_bytes(prior.read_bytes())
    objects = ["local.o", "main.o", "general.o", "desc.o"]
    libs = ["x.so", "y.so"]
    for indirect in (False, True):
        tls_executable("gcc", indirect)
        for mode in ("lazy", "now"):
            args = ["-z", mode, "-z", "relro", "-rpath", "$ORIGIN", *LIBC, *objects, *libs]
            edit(args)
            edit(args, same=True)
            exercise(prior, b"")
            objects.reverse()
            libs.reverse()
    edit(shared("lib"))
    require(min(changes) < 0 < max(changes), "expected both growing and shrinking images")
    print(f"Repaired {len(changes)} dynamic images across five profiles, {nulls} with zero stores.")


if __name__ == "__main__":
    reference = Path(sys.argv[1]).resolve(strict=True)
    with tempfile.TemporaryDirectory() as root, chdir(root):
        check(reference)
