"""Exercise the complete generated reservation and page policy in the release graph."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import memory_policy
import native_release
import release_client
import reservation
from reservation import A, PAGE
from verified import ROOT, package

DRIVER = ROOT / "fixtures/reach/arena_pages.rs"
PROGRAM = "arena_pages"
POLICY = memory_policy.POLICY
INVALID = "mmap(NULL, 0, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)"


def driver():
    # Reuse the original reservation client, including every alignment and
    # the rollback cases. Both the Cargo and Rattle clients take these bytes.
    source = reservation.CLIENT.read_bytes()
    if source.count(b"use mem_owner::") != 1 or source.count(b"fn main()") != 1:
        raise ValueError("changed reservation client")
    ownership = source.replace(b"use mem_owner::", b"use bald_memory_advice::").replace(b"fn main()", b"fn ownership()")
    return DRIVER.read_bytes() + b"\n" + ownership


def mapping_declarations(abi, folder):
    keys = {*reservation.FLAGS, "mmap", "munmap", "MAP_FAILED", "c_int"}
    decl = abi["declarations"]
    reservation.check_abi({"declarations": {key: decl[key] for key in keys}})
    names = {"MADV_HUGEPAGE": 14, "MADV_NOHUGEPAGE": 15}
    items = {key: f"pub const {key}: i32 = {value};" for key, value in names.items()}
    items["madvise"] = 'unsafe extern "C" { pub fn madvise(v0: *mut ::core::ffi::c_void, v1: usize, v2: i32) -> i32; }'
    if (not keys.union(items) <= set(abi["consumers"][POLICY]["uses"])
            or any(decl[k]["item"] != item for k, item in items.items())
            or decl["madvise"]["symbol"] != decl["mmap"]["symbol"]):
        raise ValueError("wrong memory advice declaration or consumer")
    control = (folder / "rust/lib.rs").read_text()
    translated = (folder / "src/lib.rt").read_text()
    for key in keys.union(items):
        if control.count(decl[key]["item"]) != 1 or translated.count(decl[key]["item"]) != 1:
            raise ValueError(f"missing declaration for {key}")
    code = b"""
#define _GNU_SOURCE
#include <sys/mman.h>
_Static_assert(MADV_HUGEPAGE == 14 && MADV_NOHUGEPAGE == 15, "Linux page advice");
_Static_assert(_Generic(&madvise, int (*)(void *, size_t, int): 1, default: 0), "madvise");
"""
    subprocess.run(["cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-xc", "-fsyntax-only", "-"],
                   input=code, check=True)


def hint_trace(text, fault=None):
    """Check absolute addresses within each trace. ASLR can vary between processes."""
    lines = text.splitlines()
    first, last = [i for i, line in enumerate(lines) if line.startswith("mmap(NULL, 0, ")]
    steps = iter(lines[first:last + 1])
    skipped = sum(line.startswith("madvise(") for line in lines[:first])

    def call(expected):
        actual, separator, reply = next(steps, "").partition(" = ")
        if not separator or actual.strip() != expected:
            raise ValueError((actual, expected))
        return reply

    def boundary():
        if not call(INVALID).startswith("-1 EINVAL "):
            raise ValueError("unexpected empty mapping")

    def mapping(size, prot):
        value = call(f"mmap(NULL, {size}, {prot}, MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0)")
        if not re.fullmatch(r"0x[0-9a-f]+", value) or int(value, 16) % PAGE:
            raise ValueError("unexpected mapping address")
        return int(value, 16)

    def release(start, size):
        if size and call(f"munmap({start:#x}, {size})") != "0":
            raise ValueError("failed to unmap arena")

    results = []

    def advice(start, size, request):
        reply = call(f"madvise({start:#x}, {size}, MADV_{request})")
        if fault == len(results) + 1:
            if not reply.startswith("-1 EAGAIN ") or "(INJECTED)" not in reply:
                raise ValueError("expected injected advice failure")
            results.append("EAGAIN")
        elif reply == "0":
            results.append("ok")
        elif reply.startswith("-1 EINVAL "):
            # A kernel without THP can refuse the hint.
            results.append("EINVAL")
        else:
            raise ValueError(f"unexpected page advice result {reply}")

    boundary()
    base = mapping(4 * A, "PROT_READ|PROT_WRITE")
    aligned = (base + A - 1) // A * A
    release(base, aligned - base)
    release(aligned + 3 * A, base + A - aligned)
    advice(aligned, 3 * A, "HUGEPAGE")
    advice(aligned + A, 2 * A, "NOHUGEPAGE")
    advice(aligned + 2 * A, A, "HUGEPAGE")
    release(aligned, 3 * A)
    guard = mapping(5 * PAGE, "PROT_NONE")
    advice(guard, 5 * PAGE, "NOHUGEPAGE")
    release(guard, 5 * PAGE)
    boundary()
    if next(steps, None) is not None or text.count("(INJECTED)") != int(fault is not None):
        raise ValueError("extra operation or wrong failure count")
    return skipped, results


def exercise(binary, runtime):
    symbols = subprocess.check_output(["nm", "-D", binary], text=True)
    for symbol in ("mmap", "munmap", "madvise"):
        if not re.search(rf"\bU {symbol}@GLIBC_2\.2\.5$", symbols, re.M):
            raise ValueError(f"missing GNU {symbol}")

    def trace(args, error=None):
        with tempfile.TemporaryDirectory() as folder:
            file = Path(folder) / "strace"
            flags = ["-e", f"inject={error}"] if error else []
            run = subprocess.run(["strace", "-qq", "-yy", "-o", file,
                                  "-e", "trace=mmap,munmap,mprotect,mremap,madvise",
                                  *flags, binary, *args], capture_output=True, timeout=60)
            text = file.read_text()
            if run.returncode or run.stderr or f"<{runtime}>" not in text:
                raise ValueError(f"failed mapping run {run}")
            return run.stdout, text

    operations = []
    index = None
    for injected in (False, True):
        out, log = trace([], f"mmap:error=ENOMEM:when={index}" if injected else None)
        if out != f"512 {str(injected).lower()}\n".encode():
            raise ValueError(f"unexpected mapping outcome {out}")
        index, calls = reservation.check_trace(log, injected)
        operations.append(calls)
    hints = []
    skipped = None
    for fault in (None, 1, 2, 3, 4):
        out, log = trace(["hints"], f"madvise:error=EAGAIN:when={skipped + fault}" if fault else None)
        count, results = hint_trace(log, fault)
        expected = " ".join(str(r == "ok").lower() for r in results) + "\n"
        if out != expected.encode() or (skipped is not None and count != skipped):
            raise ValueError(f"page advice returned incorrect status {out}")
        skipped = count
        hints.append(results)
    return dict(offsets=512, allocation_failure="ENOMEM", mapping_calls=operations, hints=hints)


def checked(run):
    if os.sysconf("SC_PAGE_SIZE") != PAGE or any(os.getenv(k) for k in ["LD_AUDIT", "LD_PRELOAD"]):
        raise ValueError("need 4 KiB pages and a clean loader environment")
    read, selected, labels, digest = memory_policy.checked(run)
    runtime = Path(subprocess.check_output(["cc", "-print-file-name=libc.so.6"], text=True).strip()).resolve(strict=True)
    if memory_policy.digest(runtime) != digest:
        raise ValueError("unexpected GNU runtime")
    provider = package(labels["libc"], "libc")
    mapping_declarations(json.loads((provider / "foreign-bindings.json").read_bytes()), provider)
    return read, selected, labels, runtime, digest


def main(run):
    read, selected, labels, runtime, digest = checked(run)
    client = driver()
    with tempfile.TemporaryDirectory() as name:
        control, artifacts = native_release.exact_reference(Path(name), PROGRAM, client, selected)
        release_client.cargo_configuration(read, selected, control.parent, artifacts)
        rust = exercise(control, runtime)
    rattle = release_client.translated(labels[POLICY], client, PROGRAM, lambda exe: exercise(exe, runtime))
    # Depending on ASLR an empty leading prefix may skip one munmap.
    # Both traces already verified every split against its actual base.
    if (any(rust[k] != rattle[k] for k in ("offsets", "allocation_failure", "hints"))
            or checked(run)[1:] != (selected, labels, runtime, digest) or driver() != client):
        raise ValueError("mapping results or inputs changed")
    print(json.dumps(dict(proved=False, label=labels[POLICY], runtime_sha256=digest,
                          driver_sha256=sha256(client).hexdigest(), rust=rust, rattle=rattle)))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
