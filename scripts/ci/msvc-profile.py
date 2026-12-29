"""Compare the runtime record with LINK, then train and optimize entirely through Bald."""
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from msvc_profile_tools import environments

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
    env = dict(env, BALD_INTERNAL_USER_CACHE=str(work / "cache"))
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
        if hit and b"pe-c2-replay:" not in report:
            raise RuntimeError(f"expected selection replay before C2 initialization: {report!r}")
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
        # Give LINK the original Bald PGD and unmerged counts. Restore the
        # training database so Bald has to perform its own merge below.
        image.unlink()
        report = run(tools / "link.exe", *flags, use)
        if b"profiled functions" not in report or b"pgort" in image.read_bytes().lower():
            raise RuntimeError(f"LINK did not optimize the Bald training profile: {report!r}")
        check_count(pgd, 1)
        run(image)
        run(image, "cold", expected=1)
        run(image, "a", "b", "c", expected=4)
        image.unlink()
        database.write_bytes(data)
        if use == "/LTCG:PGOPTIMIZE":
            shutil.copyfile(work / "main.obj", work / "renamed.obj")
            for args, code in [([*driver, "/opt:ref"], b"LNK1268"),
                               ([*driver[:-1], "renamed.obj"], b"LNK1269")]:
                failure = subprocess.run([*args, use], cwd=work, env=env, capture_output=True, timeout=45)
                if (not failure.returncode or code not in failure.stdout + failure.stderr
                        or database.read_bytes() != data or image.exists()):
                    raise RuntimeError(f"expected {code} before merging counts: {failure!r}")
        optimize(driver, use, "merge")
        image.unlink()
        optimize(driver, use, "reuse", hit=True)
        run(image)
        run(image, "cold", expected=1)
        run(image, "a", "b", "c", expected=4)
        if not pgd.isascii():
            first, = work.glob("*.pgc")
            check_count(pgd, 1)

            # Neither a large build directory nor retained copies of a
            # known run should launch pgomgr. Keep the objects around for
            # the fresh-count check below.
            for i in range(300):
                (work / f"unused-{i}.obj").touch()
            copies = [work / f"retained!{i}.pgc" for i in range(70)]
            for copy in copies:
                shutil.copyfile(first, copy)
            # Keep another program's pending counts in this same directory.
            run(bald, "--flavor", "lld-link", "/ltcg", "/genprofile", "/out:other.exe", "main.obj")
            run(work / "other.exe")
            foreign, = work.glob("other!*.pgc")
            contents = foreign.read_bytes()
            optimize(driver, use, "reuse", hit=True)
            if foreign.read_bytes() != contents:
                raise RuntimeError("changed another program's pending counts")
            foreign.unlink()
            for copy in copies:
                copy.unlink()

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

        # A damaged selection must revert to normal selection. The intact
        # object cache still lets C2 skip code generation.
        trace = work / "state.c2sel"
        data = bytearray(trace.read_bytes())
        data[-1] ^= 1
        trace.write_bytes(data)
        log = run(*driver, "/USEPROFILE", "/time")
        if b"pe-c2-replay:" in log or b"pe-c2-reuse:" not in log:
            raise RuntimeError(f"expected reselection after damaged transcript: {log!r}")
        optimize(driver, "/USEPROFILE", "reuse", hit=True)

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


def incremental(bald, tools, env, work, debug=False):
    """Check the compiler's work counters on a real edit, independent of link time."""
    work.mkdir()
    runtime = work.parent / "pgort140.dll"
    if runtime.is_file():
        shutil.copy(runtime, work)
    env = dict(env, VSLANG="1033", BALD_INTERNAL_USER_CACHE=str(work / "cache"))
    env.pop("BALD_CACHE", None)
    image = work / "edit.exe"
    driver = [bald, "--flavor", "lld-link", "/nologo", "/out:edit.exe", "main.obj", "add.obj"]

    def run(*args, expected=0):
        result = subprocess.run(args, cwd=work, env=env, capture_output=True, timeout=60)
        log = result.stdout + result.stderr
        if result.returncode != expected:
            raise RuntimeError(f"{args} exited {result.returncode}: {log!r}")
        return log

    if debug:
        driver.extend(["/debug", "/opt:ref"])

    def compile_part(name, body):
        (work / name).write_text(body, encoding="ascii")
        run(tools / "cl.exe", "/nologo", "/O2", "/GL", "/c", *(["/Z7"] if debug else []), name)

    def edit(delta):
        compile_part("add.c", f"__declspec(noinline) int add(int x) {{ return x + {delta}; }}")

    # The 52 straight-line functions need only one block of profile counters.
    compile_part("main.c", "int add(int);\n" + "".join(
        f"__declspec(noinline) int fn{i}(int x) {{ return x + {i}; }}\n" for i in range(50))
        + "int main(int argc, char **argv) { return add(argc)"
        + "".join(f" + fn{i}(argc) - {i + 1}" for i in range(50)) + "; }")
    edit(1)
    # LINK accepts this combination but generates a full set of probes.
    report = run(*driver, "/ltcg:incremental", "/GENPROFILE", "/ltcgout:training.iobj", "/time")
    if (b"pe-c2-full-instrumentation:" not in report or not (work / "training.iobj").is_file()
            or (work / "training.ipdb").exists()):
        raise RuntimeError(f"expected full instrumentation without an IPDB: {report!r}")
    trainer = work / "train.exe"
    image.rename(trainer)
    run(trainer, expected=2)

    def link(mode, state, expected):
        image.unlink(missing_ok=True)
        log = run(*driver, "/ltcg:incremental", mode, "/time")
        run(image, expected=expected)
        if debug and not (work / "edit.pdb").is_file():
            raise RuntimeError("missing incremental debug PDB")
        reused = b"Bald reused the unchanged MSVC LTCG object" in log
        match = re.search(rb"(\d+) of (\d+) functions [^\n]*were compiled", log)
        if not reused and b"profiled functions" not in log:
            raise RuntimeError(f"profile was not applied: {log!r}")
        if state == "cold":
            valid = not reused and (not match or int(match[1]) == int(match[2]))
        elif state == "edit":
            valid = not reused and match and 0 < int(match[1]) < int(match[2])
        else:
            valid = reused and b"pe-c2-replay:" in log and b"pe-c2-stage:" not in log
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


def debug_reuse(bald, tools, env, work):
    """Require a new PDB and a working image without a second codegen."""
    work.mkdir()
    if (work.parent / "pgort140.dll").exists():
        shutil.copy(work.parent / "pgort140.dll", work)
    env = dict(env, BALD_INTERNAL_USER_CACHE=str(work / "cache"))
    env.pop("BALD_CACHE", None)
    image, pdb = work / "debug.exe", work / "debug.pdb"

    def run(*args):
        result = subprocess.run(args, cwd=work, env=env, capture_output=True, timeout=60)
        if result.returncode:
            raise RuntimeError(f"{args} failed: {result!r}")
        return result.stdout + result.stderr

    (work / "main.c").write_text("int add(int); int main(int n, char **v) { return add(n)-2; }")
    (work / "part.c").write_text("__declspec(noinline) int add(int x) { return x+1; }")
    for mode in ("/Z7", "/Zi"):
        # The compiler PDB lives outside the linker's working directory.
        server = work.parent / "external compiler.pdb"
        run(tools / "cl.exe", "/nologo", "/O2", "/GL", mode, "/Fd" + str(server), "/c", "main.c", "part.c")
        driver = [bald, "--flavor", "lld-link", "/debug", "/opt:ref", "/time", "/out:debug.exe",
                  "/pdb:debug.pdb", "main.obj", "part.obj"]
        run(*driver, "/ltcg", "/genprofile")
        run(image)
        for method in ("/ltcg", "/ltcg:incremental"):
            output = work / "cache.iobj"
            for warm in (False, True):
                image.unlink()
                pdb.unlink()
                if method == "/ltcg":
                    output.unlink(missing_ok=True)
                log = run(*driver, method, "/useprofile", "/ltcgout:cache.iobj")
                if (b"pe-c2-reuse:" in log) != warm or (b"pe-c2-codegen:" in log) == warm:
                    raise RuntimeError(f"debug {mode} {method} warm={warm}: {log!r}")
                if warm and (b"pe-c2-replay:" not in log or b"pe-c2-stage:" in log):
                    raise RuntimeError(f"expected warm debug selection replay: {log!r}")
                if not output.is_file() or not pdb.read_bytes().startswith(b"Microsoft C/C++ MSF"):
                    raise RuntimeError("missing LTCG object or PDB")
                run(image)
            print("Verified debug reuse", mode, method, flush=True)
        if mode == "/Zi":
            server.rename(server.with_suffix(".saved"))
            failure = subprocess.run([*driver, "/ltcg", "/useprofile"], cwd=work, env=env, capture_output=True)
            if b"pe-c2-replay:" in failure.stdout + failure.stderr:
                raise RuntimeError("replayed with a missing compiler PDB")
        for path in [*work.glob("*.pgc"), *work.glob("cache.i*"), work / "debug.pgd"]:
            path.unlink()


def lazy_reuse(bald, tools, env, work):
    """Assert worker counts and program behavior on a selected lazy member edit."""
    work.mkdir()
    env = dict(env, BALD_CACHE="0")

    def run(*args, expected=0):
        result = subprocess.run(args, cwd=work, env=env, capture_output=True, timeout=90)
        if result.returncode != expected:
            raise RuntimeError(f"{args} failed: {result!r}")
        return result.stdout + result.stderr

    def compile_unit(name, body):
        (work / name).write_text(body, encoding="ascii")
        run(tools / "cl.exe", "/nologo", "/c", "/O2", "/GL", name)

    compile_unit("main.c", "int step(void); int main(void) {return step();}")
    compile_unit("part.c", "int step(void) {return 41;}")
    driver = [bald, "--flavor", "lld-link", "/ltcg:incremental", "/time", "/out:app.exe",
              "main.obj", "/start-lib", "part.obj", "/end-lib"]
    cache = work / "chosen"
    index = work / "chosen.c2idx.0"

    def build(value, indexed, replay):
        log = run(*driver, "--cache=" + str(cache))
        if ((b"pe-c2-index-worker:" in log) != indexed or (b"pe-c2-index-reuse:" in log) == indexed
                or (b"pe-c2-replay:" in log) != replay):
            raise RuntimeError(f"index worker={indexed}, replay={replay}: {log!r}")
        run(work / "app.exe", expected=value)

    build(41, True, False)
    build(41, False, True)
    if cache.exists() or not (work / "chosen.c2sel").is_file():
        raise RuntimeError("expected compiler caches only")
    data = bytearray(index.read_bytes())
    data[-1] ^= 1
    index.write_bytes(data)
    build(41, True, True)
    compile_unit("part.c", "int step(void) {return 42;}")
    build(42, True, False)
    build(42, False, True)
    log = run(*driver, "--cache=0")
    if b"pe-c2-index-worker:" not in log or b"pe-c2-replay:" in log:
        raise RuntimeError(f"expected cache opt-out: {log!r}")
    driver[3] = "/ltcg"
    build(42, False, False)
    build(42, False, True)
    (work / "chosen.ltcg").unlink()
    build(42, False, False)
    compile_unit("part.c", "int step(void) {return 43;}")
    build(43, True, False)
    build(43, False, True)
    print("Verified lazy worker counts, cache path, corruption and edits", flush=True)


def main():
    bald = Path(sys.argv[1]).resolve()
    sys.stdout.reconfigure(encoding="utf-8")
    for root, arch, tools, env in environments():
        print("Testing MSVC", root.name, arch, flush=True)
        with tempfile.TemporaryDirectory() as directory:
            if arch == "x86":
                # The x64 developer environment puts the host runtime on PATH.
                shutil.copy(root / "bin" / "Hostx86" / arch / "pgort140.dll", directory)
            check(bald, arch, tools, env, Path(directory))
            incremental(bald, tools, env, Path(directory) / "incremental")
            if root.name.startswith("14.44."):
                lazy_reuse(bald, tools, env, Path(directory) / "lazy")
                debug_reuse(bald, tools, env, Path(directory) / "debug")
                if arch == "x64":
                    incremental(bald, tools, env, Path(directory) / "debug-edit", debug=True)


if __name__ == "__main__":
    main()
