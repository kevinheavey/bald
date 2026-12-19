"""Validate and execute x64 C++ gzip edits with explicit inputs and clang-cl defaults."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import io
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tarfile
import tempfile

from validator_adler import ZLIB_SHA256


SOURCES = Path(__file__).resolve().with_name("validator-pe")
CODEC = ("deflate", "inflate", "crc32", "zutil")
AUX = ("inffast", "inftrees", "trees", "adler32")
PROVIDERS = {
    "msvcrt": ["__getmainargs", "exit", "calloc", "free", "memset"],
    "kernel32": ["GetStdHandle", "ReadFile", "WriteFile"],
}
HEADERS = "crc32 deflate inffast inffixed inflate inftrees trees zconf zlib zutil".split()
STAGES = ("fast", "best", "unused", "priority", "restore", "decode", "both", "repeat")
ROUTES = ("pe-link", "patch-link", "patch-link", "pe-link", "pe-link", "patch-link", "patch-link", "null-link")


def run(cwd, command, reject=None):
    proc = subprocess.run(command, cwd=cwd, capture_output=True, text=True, timeout=90)
    if reject is None:
        if proc.returncode == 0:
            return proc.stdout + proc.stderr
    elif proc.returncode == 1 and "panicked" not in proc.stderr and any(
        part in proc.stderr for part in (reject if isinstance(reject, tuple) else (reject,))
    ):
        return
    raise ValueError((command, reject, proc.returncode, proc.stdout, proc.stderr))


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


def controls(work, check):
    # The static library has one selected and one dormant member. A pair
    # of indexes agreeing on the wrong member must still fail.
    raw = (work/"config.lib").read_bytes()
    first = 68
    second = first + int(raw[56:66])
    second += second % 2 + 60
    if struct.unpack_from("<I", raw, second)[0] != 2:
        raise ValueError("expected two members")
    for corrupt in ("first", "second", "both"):
        bad = bytearray(raw)
        if corrupt != "second":
            bad[first+4:first+12] = raw[first+8:first+12] + raw[first+4:first+8]
        if corrupt != "first":
            bad[second+16:second+20] = raw[second+18:second+20] + raw[second+16:second+18]
        (work/"bad.lib").write_bytes(bad)
        which = "second" if corrupt == "second" else "first"
        run(work, ["bad.lib" if item == "config.lib" else item for item in check],
            which+" linker member binding")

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
    bad_check = [check[0], "bad.exe", *check[2:]]
    (work/"bad.exe").write_bytes(bad)
    run(work, bad_check, "relocation")
    (work/"bad.exe").write_bytes(image.replace(b"kernel32.dll", b"kernel33.dll"))
    run(work, bad_check, "expected string kernel32.dll")
    return 5


def retained_controls(work, check):
    run(work, check[:-3], ("PDB module", "contribution order", "literal bytes"))
    run(work, [*check[:-1], "zip.obj"], "no prior member")
    # Even the retained, now unreachable compression level body must
    # agree with the selected archive member.
    obj = (work/"level.obj").read_bytes()
    name, size, pos = struct.unpack_from("<8s8xII", obj, 20)
    code = obj[pos:pos+size]
    image = (work/"zip.exe").read_bytes()
    if name.rstrip(b"\0") != b".text" or not size or image.count(code) != 1:
        raise ValueError("ambiguous level contribution")
    (work/"bad.exe").write_bytes(image.replace(code, bytes([code[0] ^ 1])+code[1:]))
    run(work, [check[0], "bad.exe", *check[2:]], "missing movable literal")
    return 3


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
        cmd = [driver, "/out:zip.exe", "/debug", "/pdb:zip.pdb", "/entry:mainCRTStartup",
               "/nodefaultlib", "/opt:noref,noicf", "/subsystem:console", "/dynamicbase", "/fixed:no"]
        cmd += ["/incremental", "--stats", "--no-fork"] if incremental else ["/incremental:no"]
        check = [args.validator, "zip.exe", "--entry", "mainCRTStartup", "--pdb", "zip.pdb", *objects]
        for lib in libs:
            check += ["--archive", lib]
        for dll in PROVIDERS:
            check += ["--system", dll+".dll", dll+".lib"]
        if incremental:
            check += ["--incremental"]
        if mode == "lld":
            check += ["--lld"]
        if incremental and stage == "decode":
            check += ["--previous-object", "zip.obj", "prior.obj"]
        if stage in ("best", "priority", "restore", "decode", "both"):
            run(work, check, "literal bytes")
            totals["stale"] += 1
        if stage == "unused":
            run(work, check)
            totals["unused"] += 1
        if stage == "repeat":
            before = [path.read_bytes() for path in artifacts]
        log = run(work, [*cmd, *objects, *libs, *[dll+".lib" for dll in PROVIDERS]])
        if incremental:
            if route+":" not in log:
                raise ValueError(("wrong incremental route", stage, route, log))
            totals[route] += 1
            if stage == "repeat" and before != [path.read_bytes() for path in artifacts]:
                raise ValueError("no-op changed EXE or PDB bytes")
        report = run(work, check)
        retained = 3 if incremental and stage == "decode" else 0
        live = 6 if stage == "decode" else 9
        for field in ("pdb=1", "imports=7", f"extracted={live}", f"retained={retained}",
                      f"skipped={11-live-retained}"):
            if field not in report.split():
                raise ValueError((stage, field, report))
        totals["accepted"] += 1
        if stage == "fast":
            totals["controls"] += controls(work, check)
        if retained:
            totals["controls"] += retained_controls(work, check)
        if stage in ("fast", "decode"):
            print(mode, stage, report.strip(), flush=True)
        if args.wine or args.native:
            totals["executed"] += execute(work, [args.wine] if args.wine else [], stage)
    return totals


# Compiler-driven campaign. Clang infers mainCRTStartup and supplies the
# default libraries via .drectve. Only the three application objects appear
# on the command line. The checker gets the exact resolved files separately.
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


def driver_controls(work, check):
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
    image_check = [check[0], "bad.exe", *check[2:]]
    (work/"bad.exe").write_bytes(bad)
    run(work, image_check, ".CRT$XCU+0x0 relocation")
    bad = bytearray(raw)
    bad[pos+size-24] = 1
    (work/"bad.exe").write_bytes(bad)
    run(work, image_check, "literal bytes")
    if size == 304:
        bad = bytearray(raw)
        bad[pos+24:pos+32] = raw[pos+8:pos+16]
        (work/"bad.exe").write_bytes(bad)
        run(work, image_check, "unclaimed .CRT")
    wrong = check.copy()
    i, j = wrong.index("codec.lib"), wrong.index("auxil.lib")
    wrong[i], wrong[j] = wrong[j], wrong[i]
    run(work, wrong, "expected default library codec.lib")
    # Change the weak target to an auxiliary record and independently
    # change its search policy. Neither affects archive indexes or code.
    weak = (work/"weak.obj").read_bytes()
    at, count = struct.unpack_from("<II", weak, 8)
    index, = [i for i in range(count) if weak[at+i*18:at+i*18+8] == b"alias\0\0\0"]
    original = (work/"oldnames.lib").read_bytes()
    if original.count(weak) != 1:
        raise ValueError("expected one weak member")
    for offset, reason in ((0, "invalid weak target index"), (4, "unsupported weak search")):
        changed = bytearray(weak)
        struct.pack_into("<I", changed, at+(index+1)*18+offset, 1)
        (work/"wrong.lib").write_bytes(original.replace(weak, changed))
        run(work, ["wrong.lib" if arg == "oldnames.lib" else arg for arg in check], reason)
    return 5 + int(size == 304)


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


def driver_history(work, args, mode, opt=None):
    incremental = mode == "incremental"
    driver = driver_path(work, args, mode)
    command = [*CL, "-fuse-ld=lld", "/Fezip.exe"]
    if mode != "lld":
        command.append("/clang:-B"+Path(driver).parent.as_posix()+"/")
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
        check = [args.validator, "zip.exe", "--defaults", "--pdb", "zip.pdb", *objects,
                 "--system", "msvcrt.dll", "msvcrt.lib", "--archive", "oldnames.lib",
                 "--archive", "startup.lib", "--system", "kernel32.dll", "kernel32.lib",
                 "--archive", "codec.lib", "--archive", "auxil.lib"]
        if mode == "lld":
            check.append("--lld")
        if incremental:
            check.append("--incremental")
        if opt:
            check.append("--ref")
            if opt == "ref,icf":
                check.append("--icf")
        if stage == "dead":
            run(work, check)
            totals["unused"] += 1
        elif stage not in ("initial", "repeat"):
            # Merely changing the alias target preserves all code bytes
            # and DBI contributions. Only the resolved call is stale.
            reason = "relocation" if stage in ("alternate", "weak") else (
                "literal bytes", "relocation", "PDB module", "contribution order", "PDB contribution", "overlap")
            if stage == "move" and opt == "ref,icf":
                # The two surviving bodies are unchanged. The call that
                # shared low's address must now share high's address.
                reason = 'relocation Global("middle")'
            run(work, check, reason)
            totals["stale"] += 1
        if stage == "repeat":
            before = [(work/name).read_bytes() for name in ("zip.exe", "zip.pdb")]
        log = run(work, [*command, *objects, "/link", *options])
        if mode == "fresh" and "pe-link:" not in log:
            raise ValueError(("expected Bald from clang-cl", stage, log))
        if incremental:
            route = {"seed": "patch-link", "repeat": "null-link"}.get(stage, "pe-link")
            if route+":" not in log:
                raise ValueError(("wrong incremental route", stage, route, log))
            totals[route] += 1
            if stage == "repeat" and before != [(work/name).read_bytes() for name in ("zip.exe", "zip.pdb")]:
                raise ValueError("no-op changed EXE or PDB bytes")
        report = run(work, check)
        for field in ("pdb=1", "imports=8", "extracted=11", "defaults=6", "aliases=2", "constructors=2"):
            if field not in report.split():
                raise ValueError((stage, field, report))
        totals["accepted"] += 1
        if opt:
            dead = 0 if stage == "live" else 6
            folded = int(opt == "ref,icf" and stage in ("initial", "dead", "move", "live"))
            if f"dead={dead}" not in report.split() or f"folded={folded}" not in report.split():
                raise ValueError((stage, dead, folded, report))
            if stage == "initial":
                print(mode, opt, report.strip(), flush=True)
                mismatch = check[:-1] if folded else [*check, "--icf"]
                run(work, mismatch, ("literal bytes", "PDB contribution", "overlap"))
                data = (work/"zip.exe").read_bytes()
                literal = b"insufficient memory\0"
                if data.count(literal) != 1:
                    raise ValueError("expected unique zlib literal")
                (work/"bad.exe").write_bytes(data.replace(literal, b"X"+literal[1:]))
                run(work, [check[0], "bad.exe", *check[2:]], "literal bytes")
                totals["controls"] += 2
        elif stage == "initial":
            print(mode, report.strip(), flush=True)
            totals["controls"] += driver_controls(work, check)
        if args.wine or args.native:
            totals["executed"] += execute(work, [args.wine] if args.wine else [], stage, xfl)
    return totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("--linker", "--validator", "--zlib"):
        parser.add_argument(flag, type=Path, required=True)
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
    args.validator = args.validator.resolve(strict=True)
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
            expected = Counter(accepted=24, controls=16, stale=18)
            expected.update({"pe-link": 6, "patch-link": 1, "null-link": 1})
            if args.native or args.wine:
                expected["executed"] = 120
            if driver_totals != expected:
                raise ValueError((driver_totals, expected))
            print("Windows clang-cl gzip", dict(driver_totals))
            expected = Counter(accepted=24, controls=8, stale=16, unused=4)
            if args.native or args.wine:
                expected["executed"] = 120
            if optimized != expected:
                raise ValueError((optimized, expected))
            print("Windows optimized gzip", dict(optimized))
    expected = Counter(accepted=24, stale=15, controls=18, unused=3)
    expected.update({"pe-link": 3, "patch-link": 4, "null-link": 1})
    if args.native or args.wine:
        expected["executed"] = 117
    if totals != expected:
        raise ValueError((totals, expected))
    print("Windows C++ gzip", dict(totals))


if __name__ == "__main__":
    main()
