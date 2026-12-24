#!/usr/bin/env python3
"""Edit a shared library at random and compare each cached relink with a clean link.

    scripts/fuzz-shared-library-relinks.py --bald target/release/bald [--seed N] [--sessions N] [--steps N]

A relink may leave the output alone when a library's interface did not change
(clanker-docs/shared-library-interface.md). Each session makes one program and one command, and
then links it again after each edit of its libraries: of their source, which changes symbols, sizes,
versions, sections and dependencies, or of single bytes of the finished file. The output, the exit
status and the messages must be those of a clean link. A session with --race swaps the library while the
link runs. Failures are kept in the work directory.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import os
from pathlib import Path
import random
import re
import shutil
import struct
import subprocess
import tempfile
import threading

NAMES = [f"s{i}" for i in range(9)]
KINDS = ("function", "object", "notype", "tls", "gnu_indirect_function")


def symbol(rng):
    kind = rng.choices(KINDS, (8, 7, 1, 1, 1))[0]
    return {
        "kind": kind, "size": rng.choice((0, 1, 4, 8, 16, 24)), "align": rng.choice((1, 4, 8, 16, 32)),
        "weak": rng.random() < .2, "visibility": rng.choices(("", "protected", "hidden"), (9, 1, 1))[0],
        "section": rng.choices((".data", ".bss", ".rodata", ".data.rel.ro"), (4, 3, 2, 2))[0],
        "alias": rng.random() < .25, "body": rng.randrange(1 << 16), "version": rng.choice(("", "", "V1", "V2")),
    }


def library(rng):
    return {
        "symbols": {name: symbol(rng) for name in NAMES if rng.random() < .8},
        "undefined": {name for name in ("main", "u0", "u1") if rng.random() < .3},
        "soname": rng.choice(("libx.so", "libx.so", "libx.so.1", None)), "needed": rng.random() < .4,
        "runpath": rng.choice((None, None, "$ORIGIN")), "versions": rng.random() < .4,
        "flags": rng.choice(((), (), ("-z", "now"), ("-Bsymbolic",))), "filler": rng.randrange(64),
        "warning": rng.choice((None,) * 8 + ("careful", "beware")), "note": rng.choice((None,) * 4 + (1, 2)),
        "tls": rng.random() < .1, "absolute": rng.choice((None,) * 6 + (0x10, 0x20)),
    }


def edit(rng, spec):
    """One change of the source: half of them only move or change the library's own contents."""
    if rng.random() < .5 or not spec["symbols"]:
        spec["filler"] = rng.randrange(4096)
        for name in rng.sample(sorted(spec["symbols"]), min(2, len(spec["symbols"]))):
            spec["symbols"][name]["body"] = rng.randrange(1 << 16)
            if spec["symbols"][name]["kind"] == "function" and rng.random() < .5:
                spec["symbols"][name]["size"] = rng.choice((1, 3, 8, 40))
        return "contents"
    fresh = library(rng)
    if rng.random() < .3:
        field = rng.choice([field for field in spec if field != "symbols"])
        spec[field] = fresh[field]
        return field
    name = rng.choice(NAMES)
    if name not in spec["symbols"] or rng.random() < .15:
        if spec["symbols"].pop(name, None) is None:
            spec["symbols"][name] = symbol(rng)
        return "symbol"
    field = rng.choice(sorted(spec["symbols"][name]))
    spec["symbols"][name][field] = symbol(rng)[field]
    return field


def source(spec):
    out = [".text", "filler:", f".fill {spec['filler']}, 1, 0x90"]
    previous = None
    for name, one in spec["symbols"].items():
        kind = one["kind"]
        section = {"function": ".text", "gnu_indirect_function": ".text", "tls": ".tdata"}.get(kind, one["section"])
        flags = {".tdata": '"awT",@progbits', ".rodata": '"a",@progbits', ".data.rel.ro": '"aw",@progbits',
                 ".bss": '"aw",@nobits'}.get(section)
        exported = f"{name}_{one['version']}" if spec["versions"] and one["version"] else name
        out.append(f".section {section},{flags}" if flags else section)
        if one["alias"] and previous and previous[1] == section:
            out.append(f".set {exported}, {previous[0]}")
        else:
            out += [f".balign {one['align']}", f"{exported}:"]
            if section == ".bss":
                out.append(".zero 32")
            elif section == ".text":
                out += [f"mov ${one['body']}, %eax", "ret", ".fill 40, 1, 0x90"]
            else:
                out.append(f".quad {one['body']}, 0, 0, 0")
        out += [f".globl {exported}" if not one["weak"] else f".weak {exported}",
                f".type {exported}, @{'tls_object' if kind == 'tls' else kind}", f".size {exported}, {one['size']}"]
        if one["visibility"]:
            out.append(f".{one['visibility']} {exported}")
        if exported != name and one["visibility"] != "hidden":
            out.append(f".symver {exported}, {name}@@{one['version']}")
        previous = (exported, section)
    out.append(".data")
    out += [f".quad {name}" for name in sorted(spec["undefined"])]
    if spec["warning"]:
        out += ['.section .gnu.warning.s1,"",@progbits', f'.ascii "{spec["warning"]}"']
    if spec["note"]:
        out += ['.section .note.odd,"a",@note', f'.long 4, 4, 9', '.ascii "ODD\\0"', f'.long {spec["note"]}']
    if spec["tls"]:
        out += ['.section .tbss,"awT",@nobits', ".zero 8"]
    if spec["absolute"] is not None:
        out += [".globl fixed", f".set fixed, {spec['absolute']}"]
    return "\n".join([*out, '.section .note.GNU-stack,"",@progbits', ""])


def run(args, cwd, **environment):
    return subprocess.run(args, cwd=cwd, capture_output=True, text=True, errors="replace",
                          env={**os.environ, **environment}, timeout=120)


def program(rng):
    """The program's own objects: one reference of some kind to some of the names."""
    out = [".text", ".globl _start", "_start:"]
    data = [".data"]
    forms = ("call {0}@PLT", "mov {0}@GOTPCREL(%rip), %rax", "mov {0}(%rip), %rax", "lea {0}(%rip), %rax",
             "mov {0}@GOTTPOFF(%rip), %rax")
    for name in NAMES:
        for form in rng.sample(forms, rng.choices((0, 1, 2), (4, 5, 1))[0]):
            if "GOTTPOFF" not in form or rng.random() < .2:
                out.append(form.format(name))
        if rng.random() < .08:
            data.append(f".quad {name}@SIZE")
        if rng.random() < .1:
            data.append(f".quad {name}")
        if rng.random() < .04:
            data.append(f".comm {name}, {rng.choice((4, 16))}, {rng.choice((4, 16))}")
        elif rng.random() < .1:
            out.append(f".weak {name}")
        elif rng.random() < .06:
            out += [f".globl {name}", f".type {name}, @{rng.choice(('function', 'object'))}", f"{name}: ret",
                    f".size {name}, {rng.choice((0, 0, 1))}"]
    return "\n".join([*out, "ret", *data, '.section .note.GNU-stack,"",@progbits', ""])


def command(rng):
    out = list(rng.choice(((), ("-pie",), ("-shared",), ("-no-pie",), ("-no-pie", "-z", "nocopyreloc"))))
    for option, chance in (("--as-needed", .3), ("--no-allow-shlib-undefined", .2), ("--gc-sections", .3),
                           ("--no-incremental", .3), ("--export-dynamic", .2), ("--build-id", .3), ("-s", .1),
                           ("--emit-relocs", .05), ("--unresolved-symbols=ignore-all", .5), ("-rpath=.", .3),
                           ("--copy-dt-needed-entries", .1), ("--defsym=s3=7", .08), ("--wrap=s2", .05),
                           ("--no-copy-dt-needed-entries", .1), ("--icf=all", .1), ("--warn-common", .2)):
        if rng.random() < chance:
            out.append(option)
    return out


def damage(rng, data):
    """Change a few bytes where the file says something, or anywhere."""
    data = bytearray(data)
    shoff, count = struct.unpack_from("<Q", data, 40)[0], struct.unpack_from("<H", data, 60)[0]
    for _ in range(rng.choice((1, 1, 2))):
        area = rng.random()
        if area < .15:
            at = rng.randrange(64)
        elif area < .4:
            at = shoff+rng.randrange(64*count)
        elif area < .5:
            at = 64+rng.randrange(56*struct.unpack_from("<H", data, 56)[0])
        else:
            offset, size = struct.unpack_from("<QQ", data, shoff+64*rng.randrange(count)+24)
            at = offset+rng.randrange(size) if size and offset+size <= len(data) else rng.randrange(len(data))
        data[at] ^= rng.choice((1, 2, 4, 8, 16, 32, 64, 128, 255))
    return bytes(data)


def replace(path, data, rng):
    """As compilers and copies do: a new file, or the old one written over."""
    if rng.random() < .6:
        path.with_suffix(".new").write_bytes(data)
        os.replace(path.with_suffix(".new"), path)
    else:
        path.write_bytes(data)


def session(job):
    seed, options = job
    rng = random.Random(seed)
    counts = Counter()
    top = Path(tempfile.mkdtemp(prefix=f"lib{seed}-", dir=options.work))
    linkers = {}
    for name in ("ld", "ld.bfd", "ld.lld"):
        (top/"bin").mkdir(exist_ok=True)
        (top/"bin"/name).symlink_to(options.bald.resolve())
        linkers[name] = str(top/"bin"/name)
    (top/"clean").mkdir()
    linker = linkers[rng.choice(("ld", "ld.bfd", "ld.lld"))]
    maker = rng.choice(("ld.bfd", "ld.lld", linkers["ld"]))

    def build(spec, name):
        (top/f"{name}.s").write_text(source(spec))
        made = run(["as", f"{name}.s", "-o", f"{name}.o"], top)
        if made.returncode:
            return None
        args = ["-shared", *spec["flags"], f"{name}.o", "-o", f"{name}.built", "--build-id"]
        if spec["soname"]:
            args.append(f"-soname={spec['soname'].replace('libx', name)}")
        if spec["runpath"]:
            args.append(f"-rpath={spec['runpath']}")
        if spec["versions"]:
            (top/"map").write_text("V1 { };\nV2 { } V1;\n")
            args.append("--version-script=map")
        if spec["needed"] and name == "libx":
            args.append("liby.so")
        shutil.rmtree(top/"made", ignore_errors=True)
        made = run([shutil.which(maker) or maker, *args], top, BALD_CACHE="0")
        return (top/f"{name}.built").read_bytes() if made.returncode == 0 else None

    specs = {"liby": library(rng), "libx": library(rng)}
    for name, spec in specs.items():
        while (data := build(spec, name)) is None:
            spec.clear()
            spec.update(library(rng))
        (top/f"{name}.so").write_bytes(data)
    good = {name: (top/f"{name}.so").read_bytes() for name in specs}
    def link(clean):
        out = top/("clean/out" if clean else "out")
        if clean:
            out.unlink(missing_ok=True)
        done = run([linker, *args, *([] if clean else ["--stats"]), "--no-fork", "-o", str(out.relative_to(top))],
                   top, BALD_CACHE="0" if clean else str(top/"cache"))
        route = "null" if "null-link" in done.stderr else "patch" if re.search("patch-link|replace-link", done.stderr) else "full"
        # What --stats says is not a message of the link.
        said = [line for line in done.stderr.replace("clean/out", "out").splitlines()
                if any(word in line for word in ("warning", "error", "undefined", "careful", "beware"))]
        return route, done.returncode, said, out.read_bytes() if done.returncode == 0 and out.exists() else None

    def choose():
        """Another program, archive and command."""
        nonlocal args
        (top/"p.s").write_text(program(rng))
        run(["as", "p.s", "-o", "p.o"], top)
        inputs = ["p.o", "libx.so"] if rng.random() < .7 else ["p.o", "libx.so", "liby.so"]
        if rng.random() < .3:
            (top/"m.s").write_text(source({**library(rng), "undefined": set(), "versions": False}))
            run(["as", "m.s", "-o", "m.o"], top)
            run(["ar", "rcs", "libm.a", "m.o"], top)
            inputs.insert(rng.randrange(1, len(inputs)+1), "libm.a")
        args = [*command(rng), *inputs]

    args = []
    failures = []
    # Most programs would not link at all. A few of those are kept: an edit can make them link.
    for _ in range(rng.choice((1, 40, 40, 40))):
        choose()
        if link(False)[1] == 0:
            break
    first = link(False)
    counts["unchanged " + (first[0] if first[1] == 0 else "failed")] += 1
    for step in range(options.steps):
        name = rng.choice(("libx", "libx", "libx", "liby"))
        path = top/f"{name}.so"
        if rng.random() < options.damage:
            what, data = "bytes", damage(rng, good[name])
        else:
            what = edit(rng, specs[name])
            data = build(specs[name], name)
            if data is None:
                continue
            good[name] = data
        before = path.read_bytes()
        if options.race:
            stop = threading.Event()

            def swap():
                other = random.Random(step)
                while not stop.is_set():
                    replace(path, other.choice((before, data)), other)
                    stop.wait(other.random()*.01)
            thread = threading.Thread(target=swap)
            thread.start()
            for _ in range(3):
                link(False)
            stop.set()
            thread.join()
        replace(path, data, rng)
        route, *relinked = link(False)
        _, *clean = link(True)
        counts[f"{what}: {route if relinked[0] == 0 else 'failed'}"] += 1
        counts["libraries " + (route if relinked[0] == 0 else "failed")] += 1
        if relinked != clean:
            failures.append((step, what, route, name, relinked[:2], clean[:2]))
            keep = top/f"bad{step}"
            keep.mkdir()
            (keep/"before.so").write_bytes(before)
            (keep/"after.so").write_bytes(data)
            for file in ("out", "clean/out", "p.o"):
                if (top/file).exists():
                    shutil.copy(top/file, keep/file.replace("/", "-"))
            (keep/"command").write_text(" ".join([linker, *args]))
            break
        if relinked[0] == 0 and rng.random() < .2 and link(False)[0] != "null":
            failures.append((step, "a second relink of the same files was no null link"))
            break
    if not failures:
        shutil.rmtree(top)
    return seed, counts, [(str(top), failure) for failure in failures]


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--sessions", type=int, default=40)
    parser.add_argument("--steps", type=int, default=20)
    parser.add_argument("--damage", type=float, default=.3, help="the share of edits that change single bytes")
    parser.add_argument("--race", action="store_true", help="replace the library while links run")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--work", type=Path, default=Path(tempfile.gettempdir()))
    options = parser.parse_args()
    counts, failures = Counter(), []
    with ProcessPoolExecutor(options.jobs) as pool:
        jobs = [(options.seed+i, options) for i in range(options.sessions)]
        for seed, some, failed in pool.map(session, jobs):
            counts += some
            failures += failed
            for top, failure in failed:
                print(f"seed {seed}, {top}: {failure}", flush=True)
    for what, count in sorted(counts.items()):
        print(f"{count:6} {what}")
    print(f"{len(failures)} failures")
    return bool(failures)


if __name__ == "__main__":
    raise SystemExit(main())
