"""Check sparse ELF repair across ordinary, TLS and libc output profiles."""
from contextlib import chdir
from pathlib import Path
import sys
import tempfile

from link_dynamic_tls_local import SOURCE as LOCAL
from link_dynamic_tls_use import SOURCE as CONSUMER, PROBE
from link_dynamic_tls_objects import compile_objects
from link_libc import exercise
from link_libc_tls_imports import build as tls_executable
from link_reference_tools import hosted, require, run
from link_repair_cli import History


def compile_c(name, code, *flags):
    run("gcc", "-O2", "-fasynchronous-unwind-tables", *flags, "-x", "c", "-c",
        "-o", name + ".o", "-", source=code)


def shared(name):
    return ["-shared", "-soname", name + ".so", name + ".o"]


def check(ref):
    history = History(ref)
    edit, reject, prior = history.edit, history.reject, history.prior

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
        reject(["-z", "defs", *shared("reader")], "undefined reference")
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
    edit(hosted("main.o"), execute=True)
    edit([*hosted("main.o"), "-z", "now"], execute=True)
    edit([*hosted("main.o"), "-z", "now"], same=True, execute=True)
    for name, decl in [("x", "int x = 37;"), ("y", "int y __attribute__((aligned(128)));")]:
        compile_c(name, "__thread "+decl, "-fPIC")
        edit(shared(name))
        Path(name+".so").write_bytes(prior.read_bytes())
    objects = ["local.o", "main.o", "general.o", "desc.o"]
    libs = ["x.so", "y.so"]
    for indirect in (False, True):
        tls_executable("gcc", indirect)
        for mode in ("lazy", "now"):
            args = hosted("-z", mode, "-rpath", "$ORIGIN", *objects, *libs)
            edit(args)
            edit(args, same=True)
            exercise(prior, b"")
            objects.reverse()
            libs.reverse()
    edit(shared("lib"))
    history.report("dynamic images across six profiles")


if __name__ == "__main__":
    reference = Path(sys.argv[1]).resolve(strict=True)
    with tempfile.TemporaryDirectory() as root, chdir(root):
        check(reference)
