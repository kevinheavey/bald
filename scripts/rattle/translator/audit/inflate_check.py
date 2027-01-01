"""Build private raw release and strict indexed state-machine clients for zlib-rs."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import adler_combine
import codec_check
import cpu
from measure import digest
from research import bazel
from ruzstd_release import execute
from section_source import once
from verified import WORKSPACE, package, tree_hash
import zlib_release as release


def dependencies(root, libraries):
    return json.dumps(["//library/std", *(f"//{root.name}/{lib}" for lib in libraries)])


def library(root, assets, code, libraries=(), *, edition=2021, specs=True):
    name = assets.name
    deps = dependencies(root, libraries)
    crate = root / name
    (crate / "src").mkdir(parents=True)
    target = crate / "src/lib.rt"
    target.write_text(code)
    for folder in (("proofs", "specs") if specs else ("proofs",)):
        shutil.copytree(assets / folder, crate / folder)
    (crate / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_library")\n'
        f'rattle_library(name="{name}", crate_edition="{edition}", const_eval=True, debug_assertions=False, '
        f'deps={deps}, visibility=["//visibility:public"])\n')
    return target


def client(root, check, code, libraries, driver=None):
    app = root / check
    (app / "src").mkdir(parents=True)
    shutil.copyfile(code, app / "src/main.rs")
    if driver:
        shutil.copytree(driver, app / "proofs")
    (app / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_binary")\n'
        f'rattle_binary(name="{check}", crate_edition="2024", const_eval=True, debug_assertions=False, '
        f'proved=True, o3=True, fallback=False, deps={dependencies(root, libraries)})\n')


def stage(root, src, source, *, check="check", libraries=()):
    target = library(root, source.CASE, source.library(src), libraries)
    client(root, check, source.CASE / "client.rs", (source.CASE.name,))
    return target


def instrument(root, src, source, *, guest=False):
    # Append test access in private copies only. Preserve the raw method bodies.
    source.validate(src)
    if guest:
        shutil.copytree(src.parent, root)
        dest = root / "src"
    else:
        shutil.copytree(src, root)
        dest = root
    for file, addition in source.additions().items():
        with (dest / file).open("a") as out:
            out.write("\n" + addition)


def driver(source):
    return once((source.CASE / "client.rs").read_text(), source.CASE.name + "::", "zlib_rs::").encode()


def controls(work, original, control, flags, source):
    programs = {}
    shutil.copyfile(original.parent / "README.md", work / "README.md")
    for name, src in [("rust_original", original), ("rust_staged", control)]:
        root = work / name
        instrument(root, src, source)
        extra = release.control_args(flags[0], root, root)
        path = root / "check"
        subprocess.run([*flags[:flags.index("-L")], *extra, "-", "-o", path], input=driver(source), check=True)
        programs[name] = path
    return programs


def exercise(programs, cases, **kwargs):
    records, expected, stats = cases.data(cases.samples(**kwargs))
    print(json.dumps(stats, sort_keys=True), flush=True)
    for name, path in programs.items():
        for _ in range(2):
            actual = execute(path, records)
            if actual != expected:
                i = next((i for i, pair in enumerate(zip(actual, expected)) if pair[0] != pair[1]),
                         min(len(actual), len(expected)))
                raise ValueError((name, "response byte", i, actual[i:i+32], expected[i:i+32]))
        print(name, "matched twice", flush=True)


def fast_entries(gdb, work, program, request, expected, hits):
    """Verify the actual fast-loop entry count without changing the response."""
    commands = """set breakpoint pending off
break 'zlib_rs::inflate::inflate_fast_help_avx2'
commands
silent
printf "HIT\\n"
continue
end
run
"""
    with tempfile.TemporaryDirectory(dir=work) as d:
        root = Path(d)
        (root / "commands").write_text(commands)
        (root / "requests.bin").write_bytes(request)
        run = subprocess.run([gdb, "-nx", "-q", "-batch", "-iex", "set auto-load off",
                              "-ex", "set disable-randomization off", "-x", "commands", program],
                             cwd=root, capture_output=True, timeout=90, text=True,
                             env=dict(os.environ, DEBUGINFOD_URLS=""))
        if (run.returncode or "exited normally" not in run.stdout or "not defined" in run.stderr
                or run.stdout.splitlines().count("HIT") != hits or "Breakpoint 1 at" not in run.stdout
                or (root / "requests.bin").read_bytes() != request or (root / "answers.bin").read_bytes() != expected):
            raise ValueError(("unexpected AVX2 hits", program, hits, run.stdout[-400:], run.stderr[:400]))


def run(path, source, cases, mutations, machine):
    label, control = release.inputs(path)
    generated = package(label, "zlib_rs") / "src"
    before = tree_hash(source.CASE)
    flags, original = adler_combine.source()
    # Keep the remaining full-library proof gap separate from the indexed proof.
    check = bazel(label, check=False)
    if check.returncode == 0:
        raise ValueError("review newly available release proof")
    print(json.dumps(release.check_diagnostics(label, check.stderr), sort_keys=True), flush=True)
    with (tempfile.TemporaryDirectory() as d,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="state_") as a,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="state_raw_") as b,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="state_client_") as c):
        work, root, guest, app = map(Path, (d, a, b, c))
        target = stage(root, generated, source)
        instrument(guest / "zlib_rs", generated, source, guest=True)
        programs = controls(work, original, control, flags, source)
        stamp = [tree_hash(p) for p in (work, guest, root)]
        raw = cpu.translated(app, f"//{guest.name}/zlib_rs", driver(source), False)
        programs["raw_unproved"] = raw / "queries"
        programs["strict"] = codec_check.verify(root, target, "check", source.CASE.name, mutations)
        machine(programs["strict"])
        hashes = {name: digest(p) for name, p in programs.items()}
        print(json.dumps(hashes, sort_keys=True), flush=True)
        exercise(programs, cases)
        if (stamp != [tree_hash(p) for p in (work, guest, root)] or tree_hash(source.CASE) != before
                or release.inputs(path) != (label, control) or adler_combine.source() != (flags, original)
                or hashes != {name: digest(p) for name, p in programs.items()}):
            raise ValueError("inflate client inputs or executables changed")
    print("checked both Rust controls, raw translation and strict", source.CASE.name)
