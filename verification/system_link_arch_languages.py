"""Build C++ and Rust programs for other machines with the reference as linker.

The cross compilers and `rustc` call it themselves. The programs are those of
system_link_languages.py. They run in QEMU and must behave as they do with GNU
ld, LLD and Bald.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import tempfile

from link_reference_tools import require, run
from system_link import observe
from system_link_arch import LLD_LACKS, MACHINES, NO_IFUNC, NO_LLD, NO_PIE, Bench, wrong
from system_link_languages import SOURCES, audit, compiled

# rustc passes an option of LLD for LoongArch, even to GNU ld.
LACKS = {"lld": LLD_LACKS, "gnu": ("unrecognized option '--no-rosegment'", "unrecognized option \\'--no-rosegment\\'")}
RUST = {"aarch64": "aarch64-unknown-linux-gnu", "riscv64": "riscv64gc-unknown-linux-gnu",
        "loongarch64": "loongarch64-unknown-linux-gnu", "ppc64le": "powerpc64le-unknown-linux-gnu",
        "i386": "i686-unknown-linux-gnu", "x32": "x86_64-unknown-linux-gnux32", "arm": "armv7-unknown-linux-gnueabihf",
        "s390x": "s390x-unknown-linux-gnu", "ppc32": "powerpc-unknown-linux-gnu", "sparc64": "sparc64-unknown-linux-gnu"}


def cases(b, root, sources):
    """Yield name, build, and what to run in a build's directory."""
    def tools(who):
        flavor = "lld" if who in ("lld", "bald") and b.arch not in NO_LLD else "bfd"
        return [f"-B{root/f'{b.arch}-{who}'}/", f"-fuse-ld={flavor}"]

    modes = {"default": [], "optimized": ["-O2", "-pthread"], "fixed": ["-no-pie", "-fno-pie", "-O1"],
             "own-runtime": ["-static-libstdc++", "-static-libgcc"],
             "sections": ["-ffunction-sections", "-fdata-sections", "-Wl,--gc-sections,--as-needed"],
             "lazy": ["-Wl,-z,lazy", "-rdynamic", "-g"], "static": ["-static", "-O2"]}
    static_pie = b.has("rcrt1.o")
    if static_pie:
        modes["static-pie"] = ["-static-pie", "-fPIE", "-O2"]
    for name, flags in modes.items():
        def stream(who, where, flags=flags):
            run(b.cxx, *flags, *tools(who), str(compiled([b.cxx, *flags], sources/"stream.cc", root)), "-o", str(where/"out"))
        yield f"stream-{name}", stream, lambda w: [w/"out"], ()

    for name, compile_, link in (("pie", ["-fPIE"], ["-pie"]), ("copies", ["-fno-pie"], ["-no-pie"]),
                                 ("pic", ["-fPIC", "-O2"], ["-pie", "-Wl,-z,now"])):
        if "-pie" in link and b.arch in NO_PIE:
            continue
        def shared(who, where, compile_=compile_, link=link):
            run(b.cxx, "-shared", "-fPIC", *tools(who), "-Wl,-soname,libshared.so",
                str(compiled([b.cxx, "-shared", "-fPIC"], sources/"library.cc", root)),
                "-o", str(where/"libshared.so"))
            run(b.cxx, *compile_, *tools(who), *link,
                str(compiled([b.cxx, *compile_, *link], sources/"user.cc", root)), f"-L{where}", "-lshared",
                "-Wl,-rpath,$ORIGIN", "-o", str(where/"out"))
        yield f"shared-{name}", shared, lambda w: [w/"out"], ()

    # On a computer that runs x32, Rust's own runtime gives up at the first panic.
    if b.arch not in RUST or b.arch == "x32" and not b.runner:
        return
    target = RUST[b.arch]
    library = Path(run("rustc", "--print", "target-libdir", "--target", target).strip())
    if not any(library.glob("libstd-*.rlib")):
        yield "rust", None, target, ()
        return

    def rust(who):
        return ["--edition=2021", "--target", target, f"-Clinker={b.cc}", *(f"-Clink-arg={a}" for a in tools(who))]

    programs = {"default": [], "optimized": ["-O"], "dynamic": ["-Cprefer-dynamic"], "fixed": ["-Crelocation-model=static"],
                "static": ["-Ctarget-feature=+crt-static", "-Crelocation-model=static"]}
    if static_pie:
        programs["static-pie"] = ["-Ctarget-feature=+crt-static"]
    path = {"QEMU_SET_ENV": f"LD_LIBRARY_PATH={library}"}
    for name, flags in programs.items():
        def program(who, where, flags=flags):
            run("rustc", *flags, *rust(who), str(sources/"main.rs"), "-o", str(where/"out"))
        yield f"rust-{name}", program, lambda w: [w/"out"], path

    def clib(who, where):
        run("rustc", "--crate-type=cdylib", *rust(who), str(sources/"clib.rs"), "-o", str(where/"libclib.so"))
        run(b.cc, *tools(who), str(sources/"clib.c"), f"-L{where}", "-lclib", "-Wl,-rpath,$ORIGIN", "-o", str(where/"out"))
    yield "rust-cdylib", clib, lambda w: [w/"out", w/"libclib.so"], ()

    def crates(who, where):
        run("rustc", "--crate-type=dylib", "--crate-name=dep", "-Cprefer-dynamic", *rust(who), str(sources/"dep.rs"),
            "-o", str(where/"libdep.so"))
        run("rustc", "-Cprefer-dynamic", *rust(who), f"--extern=dep={where/'libdep.so'}", "-Clink-arg=-Wl,-rpath,$ORIGIN",
            str(sources/"app.rs"), "-o", str(where/"out"))
    yield "rust-dylib", crates, lambda w: [w/"out"], path


def compare(b, root, name, build, start, env):
    seen = {}
    for who in b.linkers:
        if who in wrong(f"{b.arch}-{name}"):
            continue
        where = root/f"{b.arch}-{name}-{who}"
        where.mkdir()
        try:
            build(who, where)
        except AssertionError as e:
            if any(text in str(e) for text in LACKS.get(who, ())):
                continue
            raise
        out, *args = start(where)
        # Rust prints thread numbers with its panics.
        seen[who] = observe(out, *map(str, args), env=env, runner=b.runner)[:2]
        if who == "reference":
            for path in (out, *where.glob("*.so")):
                audit(path)
        shutil.rmtree(where)
    ran = seen["reference"][1] or b.runner == ("true",)
    require(ran and seen["reference"][0] >= 0 and all(v == seen["reference"] for v in seen.values()), seen)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", type=Path, help="LLD 23 or later")
    parser.add_argument("--arch", action="append", choices=MACHINES, help="require these machines and skip others")
    parser.add_argument("--only", default="", help="run the cases whose names contain this text")
    parser.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="system-arch-languages-") as temporary:
        root = Path(temporary)
        sources = root/"sources"
        sources.mkdir()
        for name, text in SOURCES.items():
            (sources/name).write_text(text)
        work = []
        for arch in options.arch or MACHINES:
            b = Bench(arch, options.reference.resolve(), options.bald.resolve(), options.clang, options.lld and options.lld.absolute())
            if missing := b.missing():
                require(not options.arch, f"{arch} needs {', '.join(missing)}")
                print(f"skipped {arch}, which needs {', '.join(missing)}")
                continue
            for who, path in b.linkers.items():
                tools = root/f"{arch}-{who}"
                tools.mkdir()
                for called in ("ld", "ld.bfd", "ld.lld"):
                    (tools/called).symlink_to(Path(path).resolve() if who != "lld" else path)
            mine = sources
            if arch in NO_IFUNC:
                mine = root/f"sources-{arch}"
                mine.mkdir()
                for path in sources.iterdir():
                    # The resolver runs at each call instead.
                    (mine/path.name).write_text(re.sub(r'(\w+\(\)) __attribute__\(\(ifunc\("(\w+)"\)\)\);', r"\1 { return \2()(); }", path.read_text()))
            for name, build, start, env in cases(b, root, mine):
                if build is None:
                    require(not options.arch, f"rustup target add {start}")
                    print(f"skipped Rust, which needs {start}")
                elif options.only in f"{arch}-{name}":
                    work.append((b, root, name, build, start, env))
        require(work, "no matching case")

        def one(case):
            try:
                compare(*case)
            except Exception as e:  # noqa: BLE001 - report every failing case
                return f"{case[0].arch}-{case[2]}: {type(e).__name__}: {e}"
            return None
        with ThreadPoolExecutor(options.jobs) as pool:
            failed = [r for r in pool.map(one, work) if r]
    for r in failed:
        print(r)
    require(not failed, f"{len(failed)} of {len(work)} builds failed")
    print(f"{len(work)} C++ and Rust builds for other machines behaved the same with every linker")


if __name__ == "__main__":
    main()
