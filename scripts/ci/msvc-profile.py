"""Compare the runtime record with LINK, then train and optimize entirely through Bald."""
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

SOURCE = """
__declspec(noinline) int branch(int x) {
    if (x > 3) throw x;
    return x + x;
}
int main(int argc, char **) {
    try { return branch(argc) == 2 ? 0 : 1; }
    catch (int x) { return x; }
}
"""

CASES = [
    ("/GENPROFILE:PGD=Test Run.pgd,exact,counter32,path,trackeh,memmin=1234567,memmax=3456789",
     "/USEPROFILE:PGD=Test Run.pgd,aggressive", "Test Run.pgd"),
    ("/FASTGENPROFILE:counter64,noexact,nopath,notrackeh", "/USEPROFILE", "test.pgd"),
    ("/GENPROFILE:PGD=café 東京🍋.pgd", "/USEPROFILE:PGD=café 東京🍋.pgd", "café 東京🍋.pgd"),
    ("/FASTGENPROFILE", "/USEPROFILE", "test.pgd"),
    ("/LTCG:PGI", "/LTCG:PGU", "test.pgd"),
    ("/LTCG:PGINSTRUMENT", "/LTCG:PGOPTIMIZE", "test.pgd"),
]


def runtime(image):
    data = image.read_bytes()
    start = data.index(b'POGO,\0\0\0')
    # Compare the machine, probe flags, function and arc counts and memory reservations.
    return (data[start + 12:start + 28], data[start + 80:start + 84], data[start + 284:start + 288])


def check(bald, arch, tools, env, work):
    # Keep each toolset's default cache isolated, including on CI hosts
    # with no local application data directory.
    env["BALD_INTERNAL_USER_CACHE"] = str(work / "cache")
    env.pop("BALD_CACHE", None)

    def run(*args, expected=0):
        result = subprocess.run(args, cwd=work, env=env, capture_output=True, timeout=45)
        output = result.stdout + result.stderr
        if result.returncode != expected:
            raise RuntimeError(f"{args} exited {result.returncode}: {output!r}")
        return output

    def check_count(pgd, expected):
        # Even /summary can rewrite the MSF container. Inspect a copy so
        # checking the counts does not invalidate an otherwise warm link.
        copy = work / "summary.pgd"
        shutil.copyfile(work / pgd, copy)
        summary = run(tools / "pgomgr.exe", "/summary", copy)
        copy.unlink()
        match = re.search(rb"\b_?main\s+([0-9]+)", summary)
        if not match or int(match[1]) != expected:
            raise RuntimeError(f"expected {expected} calls to main in {summary!r}")

    def optimize(driver, use, expected, hit=False):
        report = run(*driver, use, "/time")
        reuse = b"pe-c2-reuse:" in report
        generated = b"pe-c2-codegen:" in report and b"profiled functions" in report
        if reuse != hit or generated == hit or f"pe-c2-profile-{expected}:".encode() not in report:
            raise RuntimeError(f"expected profile {expected}, object reuse {hit}: {report!r}")

    (work / "main.cpp").write_text(SOURCE, encoding="ascii")
    run(tools / "cl.exe", "/nologo", "/O2", "/EHsc", "/GL", "/c", "main.cpp")
    for gen, use, pgd in CASES:
        print(arch, gen, use, flush=True)
        flags = ["/nologo", "/ltcg", "/out:test.exe", "main.obj"]
        image = work / "test.exe"
        database = work / pgd
        run(tools / "link.exe", *flags, gen)
        reference = runtime(image)
        image.unlink()
        database.unlink()
        driver = [bald, "--flavor", "lld-link", *flags]
        run(*driver, gen)
        actual = runtime(image)
        if reference != actual:
            raise RuntimeError(f"PGO runtime record differs: {reference!r} vs {actual!r}")
        data = database.read_bytes()
        info = data.index(b'POGO,\0\0\0')
        if any(data[info + i:info + i + 4] != value for i, value in zip((80, 284), actual[1:])):
            raise RuntimeError("PGD memory reservations differ from the runtime record")
        run(image)
        if not list(work.glob(database.stem + "!*.pgc")):
            raise RuntimeError("no counts from training")
        training = work / "training.exe"
        if not pgd.isascii():
            shutil.copyfile(image, training)
        optimize(driver, use, "merge")
        image.unlink()
        optimize(driver, use, "reuse", hit=True)
        run(image)
        run(image, "cold", expected=1)
        run(image, "a", "b", "c", expected=4)
        if not pgd.isascii():
            first, = work.glob("*.pgc")
            check_count(pgd, 1)

            # Replace the old count file with a fresh training run, keeping
            # its name, size and filesystem timestamps identical.
            original = first.stat()
            run(training)
            second, = (path for path in work.glob("*.pgc") if path != first)
            if second.stat().st_size != original.st_size:
                raise RuntimeError("expected same-size PGCs for identical workloads")
            second.replace(first)
            os.utime(first, ns=(original.st_atime_ns, original.st_mtime_ns))
            optimize(driver, use, "merge")
            check_count(pgd, 2)
            optimize(driver, use, "reuse", hit=True)

            # /clear leaves the old identities in the history stream.
            run(tools / "pgomgr.exe", "/clear", pgd)
            optimize(driver, use, "merge")
            check_count(pgd, 1)
            optimize(driver, use, "reuse", hit=True)
        for path in work.glob("*.pgc"):
            path.unlink()
        if not pgd.isascii():
            # An already trained database must work without the raw counts.
            optimize(driver, use, "reuse", hit=True)
            check_count(pgd, 1)
        database.unlink()

    if arch == "x64" and env["VCToolsVersion"].startswith("14.44."):
        print("Checking C2 invalidation and native relinking", flush=True)
        # Change native code without changing the symbols seen by C2.
        def native(value):
            (work / "native.c").write_text(f"int native(void) {{return {value};}}", encoding="ascii")
            run(tools / "cl.exe", "/nologo", "/O2", "/c", "native.c")

        def compile_ir(value):
            source = SOURCE.replace("return x + x;", f"return x + x + {value};")
            source = 'extern "C" int native();\n' + source.replace("? 0 : 1", "? native() : 1")
            (work / "main.cpp").write_text(source, encoding="ascii")
            run(tools / "cl.exe", "/nologo", "/O2", "/EHsc", "/GL", "/c", "main.cpp")

        native(7)
        compile_ir(0)
        driver = [bald, "--flavor", "lld-link", "/nologo", "/ltcg", "/out:test.exe", "main.obj", "native.obj"]
        env["BALD_CACHE"] = str(work / "state")
        run(*driver, "/GENPROFILE")
        run(image, expected=7)
        optimize(driver, "/USEPROFILE", "merge")
        native(8)
        optimize(driver, "/USEPROFILE", "reuse", hit=True)
        run(image, expected=8)

        # An external PGD edit must invalidate the cached object even
        # though pgomgr still recognizes all of the retained count files.
        run(tools / "pgomgr.exe", "/clear", database)
        retained, = work.glob("*.pgc")
        run(tools / "pgomgr.exe", "/merge:3", retained, database)
        check_count(database, 3)
        optimize(driver, "/USEPROFILE", "reuse")
        optimize(driver, "/USEPROFILE", "reuse", hit=True)

        # Corrupt an existing cache entry, then switch code generation modes.
        cache = work / "state.pgo"
        data = bytearray(cache.read_bytes())
        data[-1] ^= 1
        cache.write_bytes(data)
        optimize(driver, "/USEPROFILE", "reuse")
        optimize(driver, "/USEPROFILE:AGGRESSIVE", "reuse")
        optimize(driver, "/USEPROFILE:AGGRESSIVE", "reuse", hit=True)
        compile_ir(1)
        optimize(driver, "/USEPROFILE:AGGRESSIVE", "reuse")
        run(image, expected=1)
        optimize(driver, "/USEPROFILE:AGGRESSIVE", "reuse", hit=True)
        optimize([*driver, "--cache=0"], "/USEPROFILE:AGGRESSIVE", "reuse")
        env["BALD_CACHE"] = "0"
        optimize(driver, "/USEPROFILE:AGGRESSIVE", "reuse")


def incremental(bald, tools, env, work):
    """Check the compiler's work counters on a real edit, independent of link time."""
    work.mkdir()
    runtime = work.parent / "pgort140.dll"
    if runtime.is_file():
        shutil.copy(runtime, work)
    env = dict(env, VSLANG="1033")
    image = work / "edit.exe"
    driver = [bald, "--flavor", "lld-link", "/nologo", "/out:edit.exe", "main.obj", "add.obj"]

    def run(*args, expected=0):
        result = subprocess.run(args, cwd=work, env=env, capture_output=True, timeout=60)
        log = result.stdout + result.stderr
        if result.returncode != expected:
            raise RuntimeError(f"{args} exited {result.returncode}: {log!r}")
        return log

    def compile_part(name, body):
        (work / name).write_text(body, encoding="ascii")
        run(tools / "cl.exe", "/nologo", "/O2", "/GL", "/c", name)

    def edit(delta):
        compile_part("add.c", f"__declspec(noinline) int add(int x) {{ return x + {delta}; }}")

    # The 52 straight-line functions need only one block of profile counters.
    compile_part("main.c", "int add(int);\n" + "".join(
        f"__declspec(noinline) int fn{i}(int x) {{ return x + {i}; }}\n" for i in range(50))
        + "int main(int argc, char **argv) { return add(argc)"
        + "".join(f" + fn{i}(argc) - {i + 1}" for i in range(50)) + "; }")
    edit(1)
    run(*driver, "/ltcg", "/GENPROFILE")
    trainer = work / "train.exe"
    image.rename(trainer)
    run(trainer, expected=2)

    def link(mode, state, expected):
        image.unlink(missing_ok=True)
        log = run(*driver, "/ltcg:incremental", mode)
        run(image, expected=expected)
        reused = b"Bald reused the unchanged MSVC LTCG object" in log
        match = re.search(rb"(\d+) of (\d+) functions [^\n]*were compiled", log)
        if not reused and b"profiled functions" not in log:
            raise RuntimeError(f"profile was not applied: {log!r}")
        if state == "cold":
            valid = not reused and (not match or int(match[1]) == int(match[2]))
        elif state == "edit":
            valid = not reused and match and 0 < int(match[1]) < int(match[2])
        else:
            valid = reused
        if not valid or not all((work / f"edit.{ext}").is_file() for ext in ("ipdb", "iobj")):
            raise RuntimeError(f"expected {state} for {mode}: {log!r}")
        if state == "edit":
            print(mode, "compiled", int(match[1]), "of", int(match[2]), "functions", flush=True)

    for i, mode in enumerate(("/USEPROFILE", "/USEPROFILE:AGGRESSIVE", "/LTCG:PGUPDATE")):
        link(mode, "cold", 2 + i)
        link(mode, "warm", 2 + i)
        if i == 0:
            # The extra argument increments add and all 50 fn calls by one.
            run(trainer, "new-counts", expected=53)
            link(mode, "cold", 2)
            link(mode, "warm", 2)
        edit(i + 2)
        link(mode, "edit", 3 + i)
        link(mode, "warm", 3 + i)


def toolsets(pinned, host, native):
    architectures = [native, "x86"] if native == "x64" else [native]
    for arch in architectures:
        yield pinned, arch
    # Also test each complete installation alongside the pinned toolset.
    for root in sorted(pinned.parent.iterdir()):
        if root == pinned or not (root / "include/vector").is_file():
            continue
        for arch in architectures:
            tools = root / "bin" / host / arch
            lib = root / "lib" / arch
            runtime = root / "bin" / "Hostx86" / arch if arch == "x86" else tools
            if (all((tools / name).is_file() for name in ("cl.exe", "link.exe", "c2.dll", "pgomgr.exe"))
                    and (lib / "libcmt.lib").is_file() and (lib / "pgort.lib").is_file()
                    and (runtime / "pgort140.dll").is_file()):
                yield root, arch


def main():
    bald = Path(sys.argv[1]).resolve()
    sys.stdout.reconfigure(encoding="utf-8")
    pinned = Path(os.environ["VCToolsInstallDir"])
    native = os.environ["VSCMD_ARG_TGT_ARCH"]
    host = Path(shutil.which("cl.exe")).parent.parent.name
    for root, arch in toolsets(pinned, host, native):
        print("Testing MSVC", root.name, arch, flush=True)
        tools = root / "bin" / host / arch
        env = os.environ.copy()
        env["VCToolsInstallDir"] = str(root) + os.sep
        env["VCToolsVersion"] = root.name
        for key in ("PATH", "LIB", "INCLUDE"):
            env[key] = ";".join(str(root / path.relative_to(pinned)) if path.is_relative_to(pinned) else str(path)
                                for path in map(Path, env[key].split(";")) if str(path) != ".")
        env["PATH"] = str(tools) + ";" + env["PATH"]
        if arch == "x86":
            env["LIB"] = ";".join(str(Path(p).with_name(arch)) if Path(p).name.lower() == "x64" else p
                                  for p in env["LIB"].split(";"))
        with tempfile.TemporaryDirectory() as directory:
            if arch == "x86":
                # The x64 developer environment puts the host runtime on PATH.
                shutil.copy(root / "bin" / "Hostx86" / arch / "pgort140.dll", directory)
            check(bald, arch, tools, env, Path(directory))
            incremental(bald, tools, env, Path(directory) / "incremental")


if __name__ == "__main__":
    main()
