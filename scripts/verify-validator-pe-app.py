"""Validate and execute eight revisions of an x64 C++ gzip filter."""
import argparse
from collections import Counter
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
    for name in CODEC+AUX+("start", "backup"):
        compile_one(work, name)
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


def execute(work, runner, stage):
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


def link_history(work, args, mode):
    incremental = mode == "incremental"
    driver = "lld-link"
    if mode != "lld":
        alias = work/("lld-link.exe" if os.name == "nt" else "lld-link")
        if os.name == "nt":
            shutil.copy2(args.linker, alias)
        else:
            alias.symlink_to(args.linker)
        driver = str(alias)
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("--linker", "--validator", "--zlib"):
        parser.add_argument(flag, type=Path, required=True)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--wine")
    group.add_argument("--native", action="store_true")
    args = parser.parse_args()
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
        for mode in ("lld", "fresh", "incremental"):
            work = base.parent/mode
            shutil.copytree(base, work)
            totals.update(link_history(work, args, mode))
    expected = Counter(accepted=24, stale=15, controls=18, unused=3)
    expected.update({"pe-link": 3, "patch-link": 4, "null-link": 1})
    if args.native or args.wine:
        expected["executed"] = 117
    if totals != expected:
        raise ValueError((totals, expected))
    print("Windows C++ gzip", dict(totals))


if __name__ == "__main__":
    main()
