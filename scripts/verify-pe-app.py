"""Link, check and run a Windows gzip through edits, with LLD and Bald.

One history names every input. The other lets clang-cl find the C runtime and
libraries. After each edit the old program must fail the check, and the new one
must pass and convert files as Python's gzip does.

--lean names a directory with PeLinkMeaningReplay, which checks the programs
against their inputs, and --pdb-checker is bald-validate-pdb. Without them the
script only links and runs. CI does that on Windows.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import io
import os
from pathlib import Path
import shlex
import shutil
import struct
import subprocess
import tarfile
import tempfile

# Debian zlib_1.3.dfsg+really1.3.1.orig.tar.gz
ZLIB_SHA256 = "60dd315c07f616887caa029408308a018ace66e3d142726a97db164b3b8f69fb"
SOURCES = Path(__file__).resolve().with_name("pe-app")
CODEC = ("deflate", "inflate", "crc32", "zutil")
AUX = ("inffast", "inftrees", "trees", "adler32")
PROVIDERS = {
    "msvcrt": ["__getmainargs", "exit", "calloc", "free", "memset"],
    "kernel32": ["GetStdHandle", "ReadFile", "WriteFile"],
}
HEADERS = "crc32 deflate inffast inffixed inflate inftrees trees zconf zlib zutil".split()
STAGES = ("fast", "best", "unused", "priority", "restore", "decode", "both", "repeat")
ROUTES = ("pe-link", "patch-link", "patch-link", "pe-link", "pe-link", "patch-link", "patch-link", "null-link")


def run(cwd, command):
    proc = subprocess.run(command, cwd=cwd, capture_output=True, text=True, timeout=90)
    if proc.returncode == 0:
        return proc.stdout + proc.stderr
    raise ValueError((command, proc.returncode, proc.stdout, proc.stderr))


def check(work, args, command, reject=None, image="zip.exe", retained=False):
    """Compare a program with the inputs of a link command, and its PDB too."""
    if not args.lean:
        return
    if reject is None:
        report = run(work, [args.lean/"PeLinkMeaningReplay", "--places", "places", image, "lld-link", *command])
        if " 0 lost exception rows" not in report:
            raise ValueError(report)
        if args.pdb_checker:
            run(work, [args.pdb_checker, *(["--retained"] if retained else []), image, "zip.pdb", "places"])
    else:
        proc = subprocess.run([args.lean/"PeLinkMeaningReplay", image, "lld-link", *command], cwd=work,
                              capture_output=True, text=True, timeout=90)
        if proc.returncode != 1 or reject not in proc.stderr or "unsupported" in proc.stderr:
            raise ValueError(("expected rejection", reject, command, proc))


def compile_one(work, name, *extra):
    source = name + (".cpp" if name == "zip" else ".c")
    flags = ["-fno-exceptions", "-fno-rtti"] if name == "zip" else []
    run(work, ["clang", "-target", "x86_64-pc-windows-msvc", "-O2", "-fno-stack-protector",
               "-fno-builtin", "-fno-autolink", "-fno-vectorize", "-fno-slp-vectorize",
               "-funwind-tables", "-g", "-gcodeview", "-DZ_SOLO", *flags, *extra,
               "-c", source, "-o", name+".obj"])


def archive(work, name, names):
    run(work, ["llvm-lib", "/machine:x64", "/out:"+name+".lib", *[obj+".obj" for obj in names]])


def prepare(work, source):
    data = source.read_bytes()
    if hashlib.sha256(data).hexdigest() != ZLIB_SHA256:
        raise ValueError("wrong zlib source archive")
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        for name in [n+".c" for n in CODEC+AUX] + [n+".h" for n in HEADERS]:
            (work/name).write_bytes(tar.extractfile("zlib-1.3.1/"+name).read())
    for name in ("start.c", "zip.cpp"):
        shutil.copyfile(SOURCES/name, work/name)
    for dll, names in PROVIDERS.items():
        (work/(dll+".def")).write_text("LIBRARY "+dll+".dll\nEXPORTS\n"+"\n".join(names)+"\n")
        run(work, ["llvm-dlltool", "-m", "i386:x86-64", "-d", dll+".def", "-l", dll+".lib"])
    (work/"backup.c").write_text("int level(void) { return 6; }")
    compile_names = CODEC+AUX+("start", "backup")
    with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 4)) as pool:
        list(pool.map(lambda name: compile_one(work, name), compile_names))
    archive(work, "backup", ("backup",))
    archive(work, "codec", CODEC)
    archive(work, "auxil", AUX)


def edit(work, stage):
    if stage in ("fast", "best"):
        level = 1 if stage == "fast" else 9
        (work/"level.c").write_text(f"int level(void) {{ return {level}; }}")
        compile_one(work, "level")
    if stage in ("fast", "unused"):
        # A non-selected member can have an unresolved dependency.
        value = 1 if stage == "fast" else 2
        (work/"unused.c").write_text(
            f"extern int orphan(void); int dormant(void) {{ return orphan()+{value}; }}")
        compile_one(work, "unused")
    if stage in ("fast", "best", "unused"):
        archive(work, "config", ("unused", "level"))
    if stage in ("fast", "decode", "both"):
        if stage == "decode":
            shutil.copyfile(work/"zip.obj", work/"prior.obj")
        compile_one(work, "zip", *(["-DDECODE_ONLY"] if stage == "decode" else []))


def execute(work, runner, stage, expected_xfl=None):
    payload = bytes(range(256))*71 + b"link verification\n"*5000 + hashlib.shake_256(b"bald").digest(8193)
    count = 0

    def app(mode, data, status=0):
        nonlocal count
        # Use files for binary standard handles on Windows and Wine. The
        # Wine server may inherit a pipe and keep it open past process exit.
        with tempfile.TemporaryFile() as stdin, tempfile.TemporaryFile() as stdout:
            stdin.write(data)
            stdin.seek(0)
            proc = subprocess.run([*runner, work/"zip.exe", mode], cwd=work, timeout=60,
                                  stdin=stdin, stdout=stdout, env=dict(os.environ, WINEDEBUG="-all"))
            if proc.returncode != status:
                raise ValueError((stage, mode, proc.returncode, status))
            count += 1
            stdout.seek(0)
            return stdout.read()

    for data in (b"", payload):
        compressed = gzip.compress(data, mtime=0)
        if app("d", compressed) != data:
            raise ValueError("decompression mismatch")
        if stage != "decode":
            packed = app("c", data)
            # Check the independent gzip header indication of level as well
            # as content. The backup library deliberately uses level six.
            xfl = {"fast": 4, "priority": 0}.get(stage, 2)
            if expected_xfl is not None:
                xfl = expected_xfl
            if gzip.decompress(packed) != data or packed[8] != xfl:
                raise ValueError(("compression mismatch", stage))
    if stage == "decode":
        app("c", payload, 1)
    app("d", gzip.compress(payload)[:-4], 3)
    return count


def controls(work, args, command):
    # Interchange two valid destinations, leaving a bijection between
    # thunks and IAT entries. Only the COFF callers identify the mistake.
    image = (work/"zip.exe").read_bytes()
    opt = struct.unpack_from("<I", image, 60)[0] + 24
    iat = struct.unpack_from("<I", image, opt+112+8*12)[0]
    header = opt+240
    name, size, start, _, pos = struct.unpack_from("<8s4I", image, header)
    if name.rstrip(b"\0") != b".text":
        raise ValueError(name)
    targets = {iat+8: iat+24, iat+24: iat+8}  # calloc and free
    bad = bytearray(image)
    for offset in range(pos, pos+size-5, 16):
        if image[offset:offset+2] != b"\xff\x25":
            continue
        pc = start + offset-pos + 6
        target = pc + struct.unpack_from("<i", image, offset+2)[0]
        if target in targets:
            struct.pack_into("<i", bad, offset+2, targets.pop(target)-pc)
    if targets:
        raise ValueError("missing CRT thunks")
    (work/"bad.exe").write_bytes(bad)
    check(work, args, command, "", "bad.exe")
    (work/"bad.exe").write_bytes(image.replace(b"kernel32.dll", b"kernel33.dll"))
    check(work, args, command, "", "bad.exe")
    return 2


def driver_path(work, args, mode):
    driver = "lld-link"
    if mode != "lld":
        alias = work/("lld-link.exe" if os.name == "nt" else "lld-link")
        if os.name == "nt":
            shutil.copy2(args.linker, alias)
        else:
            alias.symlink_to(args.linker)
        driver = str(alias)
    return driver


def link_history(work, args, mode):
    incremental = mode == "incremental"
    driver = driver_path(work, args, mode)
    totals = Counter()
    artifacts = [work/"zip.exe", work/"zip.pdb"]
    for stage, route in zip(STAGES, ROUTES, strict=True):
        edit(work, stage)
        libs = ["config.lib", "backup.lib", "auxil.lib", "codec.lib"]
        if stage == "priority":
            libs[:2] = reversed(libs[:2])
        objects = ["start.obj", "zip.obj"]
        options = ["/out:zip.exe", "/debug", "/pdb:zip.pdb", "/entry:mainCRTStartup",
               "/nodefaultlib", "/opt:noref,noicf", "/subsystem:console", "/dynamicbase", "/fixed:no"]
        options += ["/incremental", "--stats", "--no-fork"] if incremental else ["/incremental:no"]
        command = [*options, *objects, *libs, *[dll+".lib" for dll in PROVIDERS]]
        if stage in ("best", "priority", "restore", "decode", "both"):
            check(work, args, command, "")
            totals["stale"] += 1
        if stage == "unused":
            check(work, args, command)
            totals["unused"] += 1
        if stage == "repeat":
            before = [path.read_bytes() for path in artifacts]
        log = run(work, [driver, *command])
        if incremental:
            if route+":" not in log:
                raise ValueError(("wrong incremental route", stage, route, log))
            totals[route] += 1
            if stage == "repeat" and before != [path.read_bytes() for path in artifacts]:
                raise ValueError("no-op changed EXE or PDB bytes")
        # A patch keeps library members that are no longer needed.
        check(work, args, command, retained=incremental and stage == "decode")
        totals["accepted"] += 1
        if stage == "fast":
            totals["controls"] += controls(work, args, command)
        if args.wine or args.native:
            totals["executed"] += execute(work, [args.wine] if args.wine else [], stage)
    return totals


# Compiler-driven campaign. Clang infers mainCRTStartup and supplies the
# default libraries via .drectve. Only the three application objects appear
# on the command line.
MINGW_SHA256 = "0bf89cf7454cccb49cd2a46a6f7b33896f6ae3a1a2fe33e02c40be6155bbb385"
DRIVER_STAGES = ("initial", "seed", "alternate", "strong", "weak", "reverse", "restore", "repeat")
XFL = (4, 2, 0, 4, 2, 0, 4, 4)
CL = ["clang", "--driver-mode=cl", "/nologo"]


def startup(work, package):
    if hashlib.sha256(package.read_bytes()).hexdigest() != MINGW_SHA256:
        raise ValueError("wrong MinGW-w64 SDK package")
    run(work, ["llvm-ar", "x", package.resolve(), "data.tar.xz"])
    with tarfile.open(work/"data.tar.xz") as tar:
        archive_path = "./usr/x86_64-w64-mingw32/lib/libmingw32.a"
        (work/"libmingw32.a").write_bytes(tar.extractfile(archive_path).read())
    (work/"data.tar.xz").unlink()
    member = "lib64_libmingw32_a-cinitexe.o"
    run(work, ["llvm-ar", "x", "libmingw32.a", member])
    run(work, ["llvm-objcopy", "--strip-debug", member, "init.obj"])
    for name in ("config.cpp", "second.cpp", "rates.c"):
        shutil.copyfile(SOURCES/name, work/name)
    with (work/"msvcrt.def").open("a") as file:
        file.write("_initterm\n")
    run(work, ["llvm-dlltool", "-m", "i386:x86-64", "-d", "msvcrt.def", "-l", "msvcrt.lib"])
    compile_cl(work, "start.c", "/DINITIALIZERS")
    compile_cl(work, "zip.cpp")
    archive(work, "startup", ("start", "init"))


def compile_cl(work, src, *options):
    run(work, [*CL, "/c", "/MD", "/GS-", "/O2", "/Gy-", "/Z7", "/GR-", "/DZ_SOLO",
               "/clang:-fno-builtin", "/clang:-funwind-tables", *options, src])


def driver_edit(work, stage):
    if stage in ("initial", "seed", "alternate", "restore"):
        flags = ["/DSEED=3" if stage in ("initial", "restore") else "/DSEED=4"]
        if stage == "alternate":
            flags.append("/DTUNED")
        compile_cl(work, "config.cpp", *flags)
    if stage in ("initial", "strong", "restore"):
        compile_cl(work, "second.cpp", *(["/DOVERRIDE"] if stage == "strong" else []))
    if stage in ("initial", "weak", "restore"):
        target = "replacement" if stage == "weak" else "seed"
        (work/"weak.s").write_text(f".weak alias\n.set alias, {target}\n")
        run(work, ["clang", "-target", "x86_64-windows-msvc", "-c", "weak.s", "-o", "weak.obj"])
        archive(work, "oldnames", ("weak",))


def driver_controls(work, args, command):
    raw = (work/"zip.exe").read_bytes()
    header = struct.unpack_from("<I", raw, 60)[0]
    sections = struct.unpack_from("<H", raw, header+6)[0]
    rows = (struct.unpack_from("<8s4I", raw, header+264+40*i) for i in range(sections))
    _, size, _, _, pos = next(r for r in rows if r[0].rstrip(b"\0") == b".CRT")
    if size not in (48, 304):
        raise ValueError(("CRT length", size))
    # Two perfectly valid executable addresses, with DIR64 entries intact.
    # They must be called in input order. The sentinel must stay null.
    bad = bytearray(raw)
    bad[pos+8:pos+24] = raw[pos+16:pos+24]+raw[pos+8:pos+16]
    (work/"bad.exe").write_bytes(bad)
    check(work, args, command, ".CRT$XC", "bad.exe")
    bad = bytearray(raw)
    bad[pos+size-24] = 1
    (work/"bad.exe").write_bytes(bad)
    check(work, args, command, "", "bad.exe")
    if size == 304:
        bad = bytearray(raw)
        bad[pos+24:pos+32] = raw[pos+8:pos+16]
        (work/"bad.exe").write_bytes(bad)
        check(work, args, command, ".CRT$XC", "bad.exe")
    # Another target of the weak alias, for which the program was not linked.
    weak = (work/"weak.obj").read_bytes()
    at, count = struct.unpack_from("<II", weak, 8)
    index, = [i for i in range(count) if weak[at+i*18:at+i*18+8] == b"alias\0\0\0"]
    original = (work/"oldnames.lib").read_bytes()
    if original.count(weak) != 1:
        raise ValueError("expected one weak member")
    changed = bytearray(weak)
    struct.pack_into("<I", changed, at+(index+1)*18, 1)
    try:
        (work/"oldnames.lib").write_bytes(original.replace(weak, changed))
        check(work, args, command, "")
    finally:
        (work/"oldnames.lib").write_bytes(original)
    return 3 + int(size == 304)


# Move middle between two equivalence classes, then split it out.
# While the even/odd pair is unreachable a change to BASE has no effect.
OPT_STAGES = ("initial", "dead", "move", "split", "live", "drop")
OPT_XFL = (4, 4, 2, 0, 0, 0)


def optimized_edit(work, stage):
    if stage == "initial":
        driver_edit(work, stage)
    if stage in ("initial", "live", "drop"):
        compile_cl(work, "second.cpp", "/DRATES", *(["/DLIVE"] if stage == "live" else []))
    if stage not in ("live", "drop"):
        bias = {"move": 2, "split": 3}.get(stage, 1)
        base = int(stage == "dead")
        run(work, [*CL, "/c", "/Gy", "/MD", "/GS-", "/O2", "/Z7", f"/DBIAS={bias}", f"/DBASE={base}", "rates.c"])


def link_words(work, command):
    """The arguments that clang-cl gives the linker."""
    at = command.index("/link")
    log = run(work, [*command[:at], "-###", *command[at:]])
    line, = [l for l in log.splitlines() if l.startswith(" ")]
    return shlex.split(line)[1:]


def driver_history(work, args, mode, opt=None):
    incremental = mode == "incremental"
    driver = driver_path(work, args, mode)
    compiler = [*CL, "-fuse-ld=lld", "/Fezip.exe"]
    if mode != "lld":
        compiler.append("/clang:-B"+Path(driver).parent.as_posix()+"/")
    options = ["/debug", "/pdb:zip.pdb", "/opt:"+(opt or "noref,noicf"), "/subsystem:console"]
    options.append("/incremental" if incremental else "/incremental:no")
    if mode != "lld":
        options.extend(["--stats", "--no-fork"])
    totals = Counter()
    stages, flags = (OPT_STAGES, OPT_XFL) if opt else (DRIVER_STAGES, XFL)
    for stage, xfl in zip(stages, flags, strict=True):
        objects = ["config.obj", "second.obj", "zip.obj"]
        if opt:
            optimized_edit(work, stage)
            objects.append("rates.obj")
        else:
            driver_edit(work, stage)
        if stage == "reverse":
            objects[:2] = reversed(objects[:2])
        command = [*compiler, *objects, "/link", *options]
        linked = link_words(work, command)
        if stage == "dead":
            check(work, args, linked)
            totals["unused"] += 1
        elif stage not in ("initial", "repeat"):
            # Another alias changes no code or PDB, only what a call means. When a
            # call moves between folded functions, both bodies stay the same.
            check(work, args, linked, "")
            totals["stale"] += 1
        if stage == "repeat":
            before = [(work/name).read_bytes() for name in ("zip.exe", "zip.pdb")]
        log = run(work, command)
        if mode == "fresh" and "pe-link:" not in log:
            raise ValueError(("expected Bald from clang-cl", stage, log))
        if incremental:
            route = {"seed": "patch-link", "repeat": "null-link"}.get(stage, "pe-link")
            if route+":" not in log:
                raise ValueError(("wrong incremental route", stage, route, log))
            totals[route] += 1
            if stage == "repeat" and before != [(work/name).read_bytes() for name in ("zip.exe", "zip.pdb")]:
                raise ValueError("no-op changed EXE or PDB bytes")
        check(work, args, linked)
        totals["accepted"] += 1
        if opt:
            if stage == "initial":
                if opt == "ref,icf":
                    # Two functions at one address need the option.
                    check(work, args, ["/opt:ref,noicf" if w == "/opt:ref,icf" else w for w in linked], "")
                    totals["controls"] += 1
                data = (work/"zip.exe").read_bytes()
                literal = b"insufficient memory\0"
                if data.count(literal) != 1:
                    raise ValueError("expected unique zlib literal")
                (work/"bad.exe").write_bytes(data.replace(literal, b"X"+literal[1:]))
                check(work, args, linked, "contents were changed", "bad.exe")
                totals["controls"] += 1
        elif stage == "initial":
            totals["controls"] += driver_controls(work, args, linked)
        if args.wine or args.native:
            totals["executed"] += execute(work, [args.wine] if args.wine else [], stage, xfl)
    return totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("--linker", "--zlib"):
        parser.add_argument(flag, type=Path, required=True)
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--pdb-checker", type=Path)
    parser.add_argument("--mingw", type=Path, help="also run clang-cl startup histories with the pinned SDK")
    parser.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 4),
                        help="histories to run concurrently")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--wine")
    group.add_argument("--native", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.native and os.name != "nt":
        parser.error("--native requires Windows")
    args.linker = args.linker.resolve(strict=True)
    for name in ("lean", "pdb_checker"):
        if value := getattr(args, name):
            setattr(args, name, value.resolve(strict=True))
    # Repeated edits measure route correctness independently of the
    # driver's normal timing-based backoff.
    os.environ["BALD_INTERNAL_REPLACE_SPACING"] = "0"
    totals = Counter()
    with tempfile.TemporaryDirectory() as temp:
        base = Path(temp).resolve()/"source"
        base.mkdir()
        prepare(base, args.zlib)

        def run_link(mode):
            work = base.parent/mode
            shutil.copytree(base, work)
            return link_history(work, args, mode)

        modes = ("lld", "fresh", "incremental")
        if args.jobs <= 1:
            for mode in modes:
                totals.update(run_link(mode))
        else:
            with ThreadPoolExecutor(max_workers=min(args.jobs, len(modes))) as pool:
                for result in pool.map(run_link, modes):
                    totals.update(result)

        if args.mingw:
            startup(base, args.mingw)

            def run_driver(mode, opt=None):
                name = ("driver-"+mode) if opt is None else (mode+"-"+opt)
                work = base.parent/name
                shutil.copytree(base, work)
                return driver_history(work, args, mode, opt)

            driver_specs = [("lld", None), ("fresh", None), ("incremental", None)]
            opt_specs = [(mode, opt) for mode in ("lld", "fresh") for opt in ("ref,noicf", "ref,icf")]
            driver_totals = Counter()
            optimized = Counter()
            if args.jobs <= 1:
                for mode, opt in driver_specs:
                    driver_totals.update(run_driver(mode, opt))
                for mode, opt in opt_specs:
                    optimized.update(run_driver(mode, opt))
            else:
                with ThreadPoolExecutor(max_workers=min(args.jobs, len(driver_specs)+len(opt_specs))) as pool:
                    driver_futures = [pool.submit(run_driver, mode, opt) for mode, opt in driver_specs]
                    opt_futures = [pool.submit(run_driver, mode, opt) for mode, opt in opt_specs]
                    for future in driver_futures:
                        driver_totals.update(future.result())
                    for future in opt_futures:
                        optimized.update(future.result())
            expected = Counter(accepted=24, controls=10, stale=18)
            expected.update({"pe-link": 6, "patch-link": 1, "null-link": 1})
            if args.native or args.wine:
                expected["executed"] = 120
            if driver_totals != expected:
                raise ValueError((driver_totals, expected))
            print("Windows clang-cl gzip", dict(driver_totals))
            expected = Counter(accepted=24, controls=6, stale=16, unused=4)
            if args.native or args.wine:
                expected["executed"] = 120
            if optimized != expected:
                raise ValueError((optimized, expected))
            print("Windows optimized gzip", dict(optimized))
    expected = Counter(accepted=24, stale=15, controls=6, unused=3)
    expected.update({"pe-link": 3, "patch-link": 4, "null-link": 1})
    if args.native or args.wine:
        expected["executed"] = 117
    if totals != expected:
        raise ValueError((totals, expected))
    print("Windows C++ gzip", dict(totals))


if __name__ == "__main__":
    main()
