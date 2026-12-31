"""Compare the release allocator's glibc tuning, System resize and whole-page advice."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

import application
from measure import digest
import memory_policy
import native_release
import release_client
import system_alloc
from verified import ROOT, completed, package

NAME = "bald-alloc-pages"
CRATE = "bald_alloc_pages"
PROGRAM = "alloc_pages"
DRIVER = ROOT / "fixtures/reach/alloc_pages.rs"
MONITOR = ROOT / "audit/mallopt.c"
GRAPH = {**memory_policy.GRAPH, NAME: [memory_policy.POLICY, "libc"]}
LOADER = Path("/lib64/ld-linux-x86-64.so.2")
PAGE = 4096
CHUNK = 2 << 20
REQUESTS = [
    (False, CHUNK, PAGE, CHUNK + PAGE),
    (True, CHUNK - 1, 8, CHUNK),
    (True, CHUNK, 16, CHUNK + PAGE + 1),
    (True, CHUNK + 1, PAGE, CHUNK + 2 * PAGE - 1),
    (True, CHUNK + PAGE, 65536, 2 * CHUNK),
]
OPTIONS = {"M_MMAP_THRESHOLD": -3, "M_TRIM_THRESHOLD": -1, "M_ARENA_MAX": -8}


def checked_source(original, generated, tuning, emitted):
    alloc = b"use std::alloc::{GlobalAlloc, Layout, System};"
    bridge = b"use rt_system ::{GlobalAlloc, Layout, System};"
    exports = (rb"\n#\[doc\(hidden\)\]\npub mod __bald_dispatch \{\n"
               rb"(?:pub use ::bald_memory_advice::__bald_dispatch::\{[A-Za-z_, ]+\};\n)+\}\n")
    if (not original.startswith(alloc) or original.count(alloc) != 1
            or not re.fullmatch(re.escape(original.replace(alloc, bridge)) + exports, generated)):
        raise ValueError("review changed allocation and page advice code")
    gnu = b'#[cfg(all(target_os = "linux", target_env = "gnu"))]'
    active = b'#[cfg(all(target_os = "linux", all()))]'
    if tuning.count(gnu) != 3 or tuning.replace(gnu, active) != emitted:
        raise ValueError("review changed glibc tuning source")


def declarations(abi):
    expected = {k: f"pub const {k}: i32 = {v};" for k, v in OPTIONS.items()}
    expected["mallopt"] = 'unsafe extern "C" { pub fn mallopt(v0: i32, v1: i32) -> i32; }'
    if (abi["consumers"][NAME]["uses"] != sorted(expected)
            or any(abi["declarations"][k]["item"] != v for k, v in expected.items())
            or abi["declarations"]["mallopt"]["symbol"] !=
            {"version": "GLIBC_2.2.5", "weak": True, "ifunc": False}):
        raise ValueError("unexpected glibc allocator declarations")


def checked(run):
    _, base, prior, runtime_hash = memory_policy.checked(run)
    manifest, _ = completed(run, ["reach", "bald", "--release"])
    read, entries, selected, abi = application.binding_survey(run, GRAPH, "libc")
    labels = {k: e["label"] for k, e in entries.items()}
    if (selected != {**base, CRATE: selected[CRATE]} or labels != {**prior, NAME: labels[NAME]}
            or abi["runtime_sha256"] != runtime_hash):
        raise ValueError("changed memory dependency closure")
    unit = entries[NAME]
    folder = package(unit["label"], CRATE)
    bridge, _, archive = system_alloc.checked_system(manifest, read, unit, CRATE)
    application.check_deps(folder, [bridge, *[labels[k] for k in GRAPH[NAME]]])
    application.checked_reexport(entries, abi, NAME, "libc")
    declarations(abi)
    library = Path(selected[CRATE]["source"])
    checked_source(library.read_bytes(), (folder / "src/lib.rs").read_bytes(),
                   library.with_name("system_heap.rs").read_bytes(), (folder / "src/system_heap.rs").read_bytes())
    runtime = Path(subprocess.check_output(["cc", "-print-file-name=libc.so.6"], text=True).strip()).resolve(strict=True)
    symbols = subprocess.check_output(["nm", "-D", runtime], text=True)
    public = re.findall(r"^([0-9a-f]+) W mallopt@@GLIBC_2\.2\.5$", symbols, re.M)
    inner = re.findall(r"^([0-9a-f]+) T __libc_mallopt@@GLIBC_2\.2\.5$", symbols, re.M)
    if digest(runtime) != runtime_hash or len(public) != 1 or public != inner:
        raise ValueError("unexpected runtime or mallopt alias")
    return read, selected, labels, runtime, runtime_hash, archive


def observations(stdout, stderr, trace, count):
    """Check each implementation against its own pointer values and CPU estimate."""
    lines = stdout.splitlines()
    if (len(lines) != 2 + 2 * len(REQUESTS) or lines[-1] != "complete"
            or not re.fullmatch(r"cpus [1-9]\d*", lines[0])):
        raise ValueError("unexpected allocator output")
    cpus = int(lines[0].split()[1])
    if cpus > count:
        raise ValueError("parallelism exceeds affinity")
    settings = [(-3, 1 << 30, 1), (-1, (1 << 31) - 1, 1), (-8, 1, 1), (-8, cpus * 8, 1)]
    if stderr != b"".join(struct.pack("<iii", *s) for s in settings):
        raise ValueError("wrong glibc allocator options or result")
    advice = []
    for i, (active, size, align, grown) in enumerate(REQUESTS):
        for j, (op, length) in enumerate([("alloc", size), ("grow", grown)]):
            row = re.fullmatch(rf"{op} ([1-9]\d*) {length} {align}", lines[1 + 2 * i + j])
            if not row or int(row[1]) % align or int(row[1]) + length > 1 << 63:
                raise ValueError("missing or misaligned allocation")
            if active and length >= CHUNK:
                start = ((int(row[1]) + PAGE - 1) // PAGE) * PAGE
                end = ((int(row[1]) + length) // PAGE) * PAGE
                advice.append(f"madvise({hex(start)}, {end-start}, MADV_HUGEPAGE) = 0")
    if trace.splitlines() != [*advice, "+++ exited with 0 +++"]:
        raise ValueError("changed whole-page advice")
    return {"cpus": cpus, "mallopt": settings, "huge_page_calls": len(advice)}


def exercise(exe, folder, observer, runtime, masks):
    image = [LOADER, "--preload", observer]
    linked = subprocess.check_output([*image, "--list", exe], text=True)
    used, = re.findall(r"libc\.so\.6 => (\S+) ", linked)
    if Path(used).resolve(strict=True) != runtime:
        raise ValueError("different linked libc")
    log = folder / "trace"
    results = {}
    for mask in masks:
        pin = ["taskset", "-c", ",".join(map(str, mask))]
        args = [*pin, "strace", "-o", log, "-e", "trace=madvise", *image, exe]
        observed = subprocess.run(args, capture_output=True, check=True)
        result = observations(observed.stdout.decode(), observed.stderr, log.read_text(), len(mask))
        # Also run the unmodified executable without the observer. Heap addresses can vary.
        plain = subprocess.run([*pin, exe], capture_output=True, check=True)
        def shape(data):
            return re.sub(rb"^(alloc|grow) [0-9]+ ", rb"\1 ", data, flags=re.M)
        if plain.stderr or shape(plain.stdout) != shape(observed.stdout):
            raise ValueError("observer changed client output")
        results[len(mask)] = result
    return results


def main(run):
    read, selected, labels, runtime, runtime_hash, archive = checked(run)
    source, monitor = DRIVER.read_bytes(), MONITOR.read_bytes()
    cpus = sorted(os.sched_getaffinity(0))
    masks = [cpus[:n] for n in sorted({1, 2, 4, len(cpus)}) if n <= len(cpus)]
    with tempfile.TemporaryDirectory() as name:
        folder = Path(name)
        observer = folder / "mallopt.so"
        subprocess.run(["cc", "-x", "c", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-fPIC",
                        "-shared", "-o", observer, "-"], input=monitor, check=True)
        monitor_hash = digest(observer)
        control, artifacts = native_release.exact_reference(folder, PROGRAM, source, selected)
        release_client.cargo_configuration(read, selected, control.parent, artifacts)
        rust = exercise(control, folder, observer, runtime, masks)
        rattle = release_client.translated(labels[NAME], source, PROGRAM,
                                          lambda exe: exercise(exe, folder, observer, runtime, masks))
        if monitor_hash != digest(observer):
            raise ValueError("changed glibc observer")
    if (source != DRIVER.read_bytes() or monitor != MONITOR.read_bytes() or cpus != sorted(os.sched_getaffinity(0))
            or (selected, labels, runtime, runtime_hash, archive) != checked(run)[1:]):
        raise ValueError("changed allocator inputs")
    differences = [n for n in rust if rust[n]["cpus"] != rattle[n]["cpus"]]
    if any(rattle[n]["cpus"] != n for n in rattle) or any(rattle[n] != rust[n] for n in rust if n not in differences):
        raise ValueError("review allocator or parallelism changes")
    print(json.dumps(dict(proved=False, labels=labels, runtime_sha256=runtime_hash, system_sha256=archive,
                          source=sha256(source).hexdigest(), observer=sha256(monitor).hexdigest(),
                          affinity=cpus, different_arena_limits=differences, rust=rust, rattle=rattle),
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
