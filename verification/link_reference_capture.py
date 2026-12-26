"""Replay recorded links with the Lean linker, after their build directories are gone.

`bald-validate-capture` records links by GNU ld, LLD and Bald. Each has to replay from
the capture alone. A changed byte in any file of a capture is an error. So is
a lookup that was not recorded, even in a manifest with a valid digest.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

from link_reference_tools import require, run
from system_link import Bench, compile_all

ROOT = Path(__file__).resolve().parent.parent
MAIN = """
#include <errno.h>
#include <stdlib.h>
#include <string.h>
int near(int), far(int);
int main(int argc, char **argv) {
    char *text = strdup(argv[0]);
    size_t n = strlen(text);
    free(text);
    errno = 0;
    return n == 0 || near(argc)+far(argc) != 5 || errno;
}
"""
NEAR = "int far(int); int near(int n) { return n+1; } int (*saved)(int) = far;"
# The second version has another constant and a longer body.
FAR = "int far(int n) { return n+2; }"
EDITED = "int far(int n) { volatile int k = n; for (int i = 0; i < 9; i++) k += i; return k-34; }"
STATUS = {0: "verified", 1: "contradiction", 2: "unsupported", 3: "missing_or_invalid_evidence"}


def schema():
    """The function that the scripts for large programs read verdicts with."""
    path = ROOT/"scripts/validator-corpus.py"
    sys.path.append(str(path.parent))
    spec = importlib.util.spec_from_file_location("validator_corpus", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.verdict


class Replay:
    def __init__(self, tool, snapshot):
        self.tool, self.snapshot, self.verdict = tool, snapshot, schema()

    def record(self, dest, linker, args, cwd, operation="run"):
        env = {k: v for k, v in os.environ.items() if k in ("PATH", "HOME")}
        p = subprocess.run([self.snapshot, operation, dest, linker, *args], cwd=cwd, env=env, text=True,
                           capture_output=True, timeout=120)
        require(p.returncode == 0, (linker, args, p.stderr))
        return p.stdout.split()[-1]

    def check(self, *captures, code=0, reason=""):
        """Replay captures, latest first and then oldest to newest."""
        (last, pin), *prior = captures
        command = [self.tool, "--json", "--replay-capture", last, pin]
        for path, digest in prior:
            command += ["--after", path, digest]
        p = subprocess.run(command, cwd="/", env={}, text=True, capture_output=True, timeout=60)
        require(p.returncode == code, (command, p.returncode, p.stdout, p.stderr))
        record = self.verdict(p, [digest for _, digest in prior]+[pin])
        require(record["status"] == STATUS[code] and reason in (record["first_failure"] or ""), record)
        return record


def edit(source, dest, change):
    """Copy a capture, change its manifest and give it the matching digest."""
    shutil.copytree(source, dest)
    path = dest/"manifest.json"
    manifest = json.loads(path.read_bytes())
    change(manifest)
    data = json.dumps(manifest).encode()
    path.write_bytes(data)
    return dest, hashlib.sha256(data).hexdigest()


def project(where):
    """A program that finds one part in a script and one in the second search directory."""
    for name in ("first", "second"):
        (where/name).mkdir(parents=True)
    [main, near, far, edited] = compile_all("gcc", [MAIN, NEAR, FAR, EDITED], ["-O1", "-fPIE", "-ffunction-sections"], where)
    (where/"near.o").symlink_to(near)
    shutil.copy(near, where/"first/part.o")
    # A name in a library script is looked for beside the script first.
    shutil.copy(main, where/"part.o")
    # A static link does not look for the first of these.
    for name in ("libnear.so", "libnear.a"):
        (where/"first"/name).write_text("/* A script */ INPUT(part.o)")
    run("ar", "rcs", str(where/"second/libfar.a"), far)
    run("ar", "rcs", str(where/"edited.a"), edited)
    (where/"libraries").write_text("-L first -L./second -lnear '-lfar'")
    return ["gcc", main, "-Wl,@libraries"]


def damages(replay, good, pin, where):
    """Every file of a capture matters, whether the link needed it or not."""
    def flip(name):
        bad = where/f"flip-{name}"
        shutil.copytree(good, bad)
        data = bytearray((bad/name).read_bytes())
        require(data, (name, "empty file"))
        data[len(data)//2] ^= 1
        (bad/name).write_bytes(data)
        replay.check((bad, pin), code=3, reason="SHA-256 mismatch")
        (bad/name).unlink()
        replay.check((bad, pin), code=3, reason=name)
        shutil.rmtree(bad)

    names = [p.name for p in good.iterdir()]
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(flip, names))
    replay.check((good, "0"*64), code=3, reason="SHA-256 mismatch")
    return len(names)


def manifests(replay, good, output, where):
    """Manifests with their own digest that do not belong to the link."""
    def file(manifest, ending):
        found = [row for row in manifest["files"] if row["path"].endswith(ending)]
        require(len(found) == 1, (ending, found))
        return found[0]

    def case(name, change, code, reason):
        replay.check(edit(good, where/name, change), code=code, reason=reason)

    case("unchanged", lambda m: None, 0, "")
    for ending in ("/first/libnear.so", "/first/part.o", "/first/libfar.so", "/second/libfar.a", "/libraries"):
        case("dropped"+ending.replace("/", "-"), lambda m: m["files"].remove(file(m, ending)), 3, "unrecorded lookup")
    # A library that appears, and one that was never there.
    case("vanished", lambda m: file(m, "/first/libnear.so").update(sha256=None), 3, "unrecorded lookup")
    case("appeared", lambda m: file(m, "/first/libfar.so").update(sha256=file(m, "/first/part.o")["sha256"]), 2, "")
    case("command", lambda m: m["record"]["argv"].append("another.o"), 3, "unrecorded lookup")
    case("directory", lambda m: m["record"].update(cwd="/elsewhere"), 3, "unrecorded lookup")

    def twice(m):
        row = file(m, "/second/libfar.a")
        m["files"].append({"path": row["path"].replace("/second/", "/./second//"), "sha256": None})
    case("inconsistent", twice, 3, "inconsistent observations")
    case("undefined", lambda m: file(m, "/second/libfar.a").pop("sha256"), 3, "missing field sha256")
    case("surplus", lambda m: m.update(note="x"), 3, "unknown field note")
    case("version", lambda m: m.update(version=1), 3, "version")
    case("setting", lambda m: m["record"]["environment"].update(LD_RUN_PATH="/x"), 3, "LD_RUN_PATH")
    case("option", lambda m: m["record"]["argv"].append("--no-such-option"), 2, "--no-such-option")
    case("linker", lambda m: m.update(driver="/usr/bin/mold"), 2, "unknown linker")

    # Even a file the command never asks for must pass its integrity check.
    unused = b"unused file"
    digest = hashlib.sha256(unused).hexdigest()

    def extra(m):
        m["files"].append({"path": "/unused", "sha256": digest})
    capture = edit(good, where/"extra", extra)
    blob = capture[0]/digest
    replay.check(capture, code=3, reason=digest)
    blob.write_bytes(unused)
    replay.check(capture)
    blob.write_bytes(unused[::-1])
    replay.check(capture, code=3, reason="SHA-256 mismatch")
    case("broken-option", lambda m: (extra(m), m["record"]["argv"].append("--no-such-option")), 3, digest)

    def interpreter(m):
        """The digest of a wrong output is right. The output still is not."""
        data = output.replace(b"/ld-linux-x86-64.so.2\0", b"/ld-linux-x86-64.so.3\0")
        require(data != output, "missing interpreter")
        name = hashlib.sha256(data).hexdigest()
        (where/"wrong"/name).write_bytes(data)
        m["output_sha256"] = name
    case("wrong", interpreter, 1, "different interpreter")


def usage(replay, good, pin):
    for args in ([], ["--replay-capture"], ["--replay-capture", good, "x"], ["--replay-capture", good, pin, "--after", good],
                 ["--replay-capture", good, pin, good, pin]):
        p = subprocess.run([replay.tool, *args], text=True, capture_output=True, timeout=20)
        require(p.returncode == 3 and "usage" in p.stderr and not p.stdout, (args, p))
    text = run(replay.tool, "--replay-capture", good, pin)
    require(text.startswith("verified ") and " 0 sections" not in text, text)


def behind(replay, linkers, build, saved):
    """GNU ld also opens a library that only another one needs. It gets a name from the program."""
    (build/"deep").mkdir()
    for name, source, extra in [("deep/inner.so", "int hook(void); int inner(void) { return hook(); }", []),
                                ("outer.so", "int inner(void); int outer(void) { return inner(); }",
                                 ["deep/inner.so", "-Wl,-rpath,$ORIGIN/deep", "-Wl,--allow-shlib-undefined"])]:
        run("gcc", "-shared", "-fPIC", "-nostdlib", "-x", "c", "-", "-x", "none", *(str(build/e) if "/" in e and e[0] != "-" else e for e in extra),
            "-Wl,-soname,"+Path(name).name, "-o", str(build/name), source=source)
    source = '__asm__(".globl _start\\n_start: call begin"); int outer(void); int hook(void) { return 0; }' \
             'void begin(void) { __asm__("syscall" :: "a"(60), "D"(outer())); }'
    run("gcc", "-c", "-fPIE", "-fcf-protection=none", "-fno-asynchronous-unwind-tables", "-x", "c", "-", "-o", str(build/"behind.o"), source=source)
    args = ["-pie", "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-rpath", str(build), "-rpath-link", "none", "behind.o", "outer.so", "-o", "behind"]
    pins = {}
    for who, linker in linkers.items():
        pins[f"{who}-behind"] = replay.record(saved/f"{who}-behind", linker, args, build)
    run(build/"behind")
    return pins


def reproduced(tool, linkers, argv, build):
    """LLD's --reproduce copies the inputs and writes a command that starts with `--chroot .`. The scripts among the copies still have absolute paths.
    `LinkReferenceCompare` reads that command, but the recorder does not know some of its spellings, such as `--hash-style gnu`."""
    where = build/"original"
    where.mkdir()
    using = "int spare(void); int far(int n) { return n+2+spare(); }"
    [main, near, far, wrong] = compile_all("gcc", [MAIN, NEAR, using, using.replace("n+2", "n+3")], ["-O1", "-fPIE", "-ffunction-sections"], where)
    run("gcc", "-shared", "-nostdlib", "-fPIC", "-Wl,-soname,spare.so.1", "-x", "c", "-", "-o", str(where/"spare.so"), source="int spare(void) { return 0; }")
    shutil.copy(where/"spare.so", where/"spare.so.1")
    run("ar", "rcs", str(where/"far.a"), far)
    (where/"libparts.so").write_text(f"/* A script */ GROUP({near} {where}/far.a) INPUT({where}/spare.so)")
    (where/"names.map").write_text("{ local: far; };")
    args = argv("gcc", "-pie", main, f"-L{where}", "-lparts", f"-Wl,--version-script={where}/names.map", "-o", "again")
    if args[0] == "-plugin":
        args = [arg for arg in args[2:] if not arg.startswith("-plugin-opt=")]
    subprocess.run([linkers["lld"], *args, f"--reproduce={build}/again.tar"], cwd=build, check=True, timeout=60)
    with tarfile.open(build/"again.tar") as archive:
        archive.extractall(build/"copies", filter="data")
    copies = build/"copies/again"
    words = (copies/"response.txt").read_text()
    require(words.startswith("--chroot .\n") and str(where) not in words, words)
    scripts = list(copies.rglob("libparts.so"))
    require(len(scripts) == 1 and str(where).encode() in scripts[0].read_bytes(), scripts)
    # Only the copies are right now. The originals differ, or are gone.
    shutil.copy(wrong, far)
    run("ar", "rcs", str(where/"far.a"), far)
    Path(near).unlink()

    def compare(output, *command, code=0, reason=""):
        p = subprocess.run([tool.with_name("LinkReferenceCompare"), output, *command], cwd=copies, text=True, capture_output=True, timeout=60)
        require(p.returncode == code and reason in p.stdout+p.stderr, (command, p.returncode, p.stdout, p.stderr))
    for who, linker in linkers.items():
        out = f"again-{who}"
        subprocess.run([linker, "@response.txt", "-o", out], cwd=copies, check=True, timeout=60)
        subprocess.run([copies/out], env={"LD_LIBRARY_PATH": str(where)}, check=True, timeout=20)
        flavor = "--flavor=ld.lld"
        compare(out, flavor, "@response.txt", reason="Compared ")
        compare(out, flavor, "--chroot", "/nowhere", "@response.txt", reason="Compared ")
        compare(out, flavor, "@response.txt", "--chroot", "/nowhere", code=2, reason="/nowhere/")
        compare(out, flavor, "@response.txt", "--chroot=", code=2, reason=near)
        compare(out, "@response.txt", code=2, reason="GNU ld has no option --chroot")
        good = (copies/out).read_bytes()
        bad = good.replace(b"/ld-linux-x86-64.so.2\0", b"/ld-linux-x86-64.so.3\0")
        require(bad != good, "missing interpreter")
        (copies/"bad").write_bytes(bad)
        compare("bad", flavor, "@response.txt", code=1, reason="different interpreter")
    # A file from the changed object behind the script's absolute path is wrong.
    copied = copies/str(where).lstrip("/")/"far.a"
    shutil.copy(where/"far.a", copied)
    for who in linkers:
        compare(f"again-{who}", "--flavor=ld.lld", "@response.txt", code=1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tool", type=Path, help="LinkReferenceCaptureMain")
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--snapshot", type=Path, required=True, help="the link_snapshot example of bald-validate-capture")
    options = parser.parse_args()
    bench = Bench("unused", str(options.bald.resolve()))
    replay = Replay(options.tool.resolve(), options.snapshot.resolve())

    with tempfile.TemporaryDirectory(prefix="link-capture-") as root, ThreadPoolExecutor(4) as pool:
        root = Path(root)
        tools, build, saved = root/"tools", root/"build", root/"saved"
        for folder in (tools, saved):
            folder.mkdir()
        # The recorder hashes its linker each time, and a debug build of Bald takes 2 GB.
        run("strip", "-o", str(tools/"bald"), bench.linkers["bald"])
        # The name selects the behavior, for Bald as for the others.
        linkers = {"gnu": ("gnu/ld.bfd", bench.linkers["gnu"]), "lld": ("lld/ld.lld", bench.linkers["lld"]),
                   "bald-gnu": ("bald-gnu/ld.bfd", tools/"bald"), "bald-lld": ("bald-lld/ld.lld", tools/"bald")}
        for name, target in linkers.values():
            (tools/name).parent.mkdir()
            (tools/name).symlink_to(Path(target).resolve())
        driver = project(build)

        def argv(*extra):
            return bench.argv(*driver, *extra)

        def link(who, kind, flags):
            name = f"{who}-{kind}"
            args = argv(*flags, "-o", name)
            if "lld" in who and args[0] == "-plugin":
                # Clang passes LLD no plugin, and the recorder accepts none.
                args = [arg for arg in args[2:] if not arg.startswith("-plugin-opt=")]
            pin = replay.record(saved/name, tools/linkers[who][0], args, build)
            if kind != "shared":
                run(build/name)
            return name, pin
        kinds = {"pie": ["-pie"], "fixed": ["-no-pie", "-Wl,--gc-sections"], "shared": ["-shared", "-Wl,-soname=libcapture.so"],
                 "static": ["-static"], "static-pie": ["-static-pie"]}
        jobs = [pool.submit(link, who, kind, flags) for who in linkers for kind, flags in kinds.items()]
        pins = dict(job.result() for job in jobs)

        # One history of an incremental link.
        bald = tools/linkers["bald-gnu"][0]
        history = []
        for n, library in enumerate((build/"second/libfar.a", build/"edited.a", build/"edited.a")):
            if n == 1:
                shutil.copy(library, build/"second/libfar.a")
            args = argv("-pie", "-Wl,--incremental", "-o", "edited")
            history.append((saved/f"edit{n}", replay.record(saved/f"edit{n}", bald, args, build, "run-edits")))
            run(build/"edited")
        run("gcc", "-c", "-x", "assembler", "-o", str(build/"start.o"), "-", source=".globl _start\n_start: ret\n")
        partial = replay.record(saved/"partial", tools/linkers["gnu"][0], ["-r", "start.o", "-o", "partial"], build)

        chained = behind(replay, {who: tools/linkers[who][0] for who in ("lld", "bald-lld", "gnu")}, build, saved)
        reproduced(replay.tool, {who: tools/linkers[who][0] for who in ("lld", "bald-lld")}, bench.argv, build)
        output = (build/"gnu-pie").read_bytes()
        shutil.rmtree(build)
        shutil.rmtree(tools)
        moved = root/"moved"
        saved.rename(moved)
        history = [(moved/path.name, pin) for path, pin in history]

        records = list(pool.map(lambda item: replay.check((moved/item[0], item[1])), pins.items()))
        for record in records:
            counts = record["counts"]
            require(counts["sections"] > 3 and counts["relocation_fields"] and counts["unwind_records"], record)
            require(all(row["path"].startswith("/") for row in json.loads((moved/"gnu-pie/manifest.json").read_text())["files"]), record)
        good, pin = moved/"gnu-pie", pins["gnu-pie"]
        files = damages(replay, good, pin, root)
        manifests(replay, good, output, root)
        usage(replay, good, pin)
        for name, digest in chained.items():
            replay.check((moved/name, digest))
        # Both the library and the places before it that do not have it matter.
        for path in ("/deep/inner.so", f"{build}/inner.so"):
            def forget(manifest, path=path):
                rows = [row for row in manifest["files"] if row["path"].endswith(path)]
                require(len(rows) == 1, (path, manifest["files"]))
                manifest["files"].remove(rows[0])
            replay.check(edit(moved/"gnu-behind", root/f"forgotten{len(path)}", forget), code=3, reason="unrecorded lookup")
        replay.check((moved/"partial", partial), code=2, reason="relocatable")

        full = replay.check(history[2], *history[:2])
        require(full["verified_links"] == 3 and [s["stage"] for s in full["stages"]] == [1, 2, 3], full)
        other = moved/"lld-pie", "0"*64
        require(replay.check(history[2], history[0], other, code=3)["failed_capture"] == 2, "wrong capture blamed")

        def stale(manifest):
            """The output of the link before the edit."""
            old = json.loads((history[0][0]/"manifest.json").read_text())["output_sha256"]
            shutil.copy(history[0][0]/old, root/"stale"/old)
            manifest["output_sha256"] = old
        bad = edit(history[1][0], root/"stale", stale)
        require(replay.check(history[2], history[0], bad, code=1)["failed_capture"] == 2, "wrong capture blamed")
    print(f"replayed {len(pins)+len(chained)} links by three linkers and a history of 3, and rejected each of {files} damaged files")


if __name__ == "__main__":
    main()
