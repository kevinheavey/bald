"""Audit the actual mapping owner on GNU/Linux, including failed allocations and every page offset."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from gnu_boundary import rattle, rust_programs
from measure import digest, measure
from native_release import build, target_rlib
from research import bazel, failures
from verified import ROOT, TARGET, WORKSPACE, package, tree_hash

REQUEST = "bald-memory-advice"
NAME = "bald_memory_advice"
LIB = "mem_owner"
PROGRAM = "owner_client"
SOURCE = ROOT.parents[2] / "crates" / REQUEST / "src"
CLIENT = Path(__file__).with_suffix(".rs")
PAGE = 4096
A = 2 << 20
ODD = 5 * PAGE + 77
MAX = 2**64 - 1
FLAGS = {"MAP_ANONYMOUS": 32, "MAP_NORESERVE": 16384, "MAP_PRIVATE": 2,
         "PROT_NONE": 0, "PROT_READ": 1, "PROT_WRITE": 2}


def stage():
    args = ["cargo", "test", "--locked", "-j1", "bindings::reservation::stage_mapping_owner",
            "--", "--ignored", "--exact", "--show-output"]
    result = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, text=True)
    print(result.stdout, flush=True)
    result.check_returncode()
    data, = re.findall(r"^owner evidence (.*)$", result.stdout, re.M)
    return json.loads(data)


def validated(info, temp):
    stub = package(info["provider"], "libc")
    owner = package(info["owner"], LIB)
    abi = json.loads((stub / "foreign-bindings.json").read_bytes())
    runtime = Path(subprocess.check_output(["cc", "-print-file-name=libc.so.6"], text=True).strip()).resolve(strict=True)
    # Reconstruct the selected source tree independently and account for every changed byte.
    root = (SOURCE / "lib.rs").read_bytes()
    parts = [b"#[cfg(unix)]\npub mod reservation;", b"#[cfg(any(unix, test))]\nconst HUGE: usize = 2 << 20;"]
    src = temp / "original_src"
    src.mkdir(exist_ok=True)
    (src / "lib.rs").write_bytes(b"\n".join(parts) + b"\n")
    original = (SOURCE / "reservation.rs").read_bytes()
    (src / "reservation.rs").write_bytes(original)
    consumer = abi["consumers"][LIB]
    checks = consumer["checks"]
    if (any(root.count(x) != 1 for x in parts) or abi["crate"] != "libc" or abi["target"] != TARGET
            or abi["runtime_sha256"] != digest(runtime) or abi["source_sha256"] != digest(stub / "src/lib.rs")
            or abi["proof_sha256"] != digest(stub / "proofs/Lib.antt")
            or abi["features"] != ["default", "extra_traits", "std"] or set(abi["consumers"]) != {LIB}
            or consumer["uses"] != sorted(abi["declarations"]) or checks["original_sha256"] != tree_hash(src)
            or tree_hash(src) != info["original_sha256"] or len(checks["mir_sha256"]) != 2
            or any(not re.fullmatch("[0-9a-f]{64}", h) for h in checks["mir_sha256"])):
        raise ValueError("unexpected mapping owner inputs")
    check_selection(original, info["selection"], src, owner)
    return abi, stub, owner, runtime


def check_selection(original, selection, src, owner):
    """Replay the sole active-arm selection and compare the whole source tree."""
    left = original.index(b"cfg_select!")
    right = original.index(b"};", left) + 1
    expr = b"libc::MAP_NORESERVE"
    arm = original.index(expr, left, right)
    text = bytearray(original)
    for i in range(left, right):
        if not arm <= i < arm + len(expr) and text[i] not in (10, 13):
            text[i] = 32
    (src / "reservation.rs").write_bytes(text)
    if (selection != {"rule": "cfg_select expression", "classification": "compatibility",
                      "file": "reservation.rs", "byte": left, "arm": 0, "checked": ["library", "test"],
                      "expression_sha256": sha256(expr).hexdigest()}
            or tree_hash(src) != tree_hash(owner / "src")):
        raise ValueError("unexpected transformation of the mapping owner")


def check_abi(abi):
    items = {k: f"pub const {k}: i32 = {v};" for k, v in FLAGS.items()}
    items.update({
        "c_int": "pub use ::core::ffi::c_int;",
        "MAP_FAILED": "pub const MAP_FAILED: *mut ::core::ffi::c_void = (!0usize) as *mut ::core::ffi::c_void;",
        "mmap": ('unsafe extern "C" { pub fn mmap(v0: *mut ::core::ffi::c_void, v1: usize, '
                 'v2: i32, v3: i32, v4: i32, v5: i64) -> *mut ::core::ffi::c_void; }'),
        "munmap": 'unsafe extern "C" { pub fn munmap(v0: *mut ::core::ffi::c_void, v1: usize) -> i32; }',
    })
    functions = ("mmap", "munmap")
    entries = abi["declarations"]
    symbol = {"ifunc": False, "version": "GLIBC_2.2.5", "weak": True}
    if (entries["MAP_FAILED"]["address"] != MAX or {k: d["item"] for k, d in entries.items()} != items
            or any(entries[k]["symbol"] != (symbol if k in functions else None) for k in entries)):
        raise ValueError("mapping declarations changed")
    assertions = [f'_Static_assert({k} == {v}, "{k}");' for k, v in FLAGS.items()]
    code = r"""
#define _GNU_SOURCE
#include <stdint.h>
#include <sys/mman.h>
_Static_assert((uintptr_t) MAP_FAILED == UINTPTR_MAX, "MAP_FAILED");
_Static_assert(_Generic(MAP_FAILED, void *: 1, default: 0), "MAP_FAILED type");
_Static_assert(_Generic(&mmap, void *(*)(void *, size_t, int, int, int, int64_t): 1, default: 0), "mmap");
_Static_assert(_Generic(&munmap, int (*)(void *, size_t): 1, default: 0), "munmap");
"""
    subprocess.run(["cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-xc", "-fsyntax-only", "-"],
                   input=(code + "\n".join(assertions)).encode(), check=True)


def reference(info, abi):
    args, selected, objects = build([REQUEST], [NAME])
    owner = selected[NAME]
    system, = [o for p, o in objects.items() if p.suffix == ".rlib" and target_rlib(p)
               and o["target"]["name"] == "libc"]
    if (Path(owner["target"]["src_path"]) != SOURCE / "lib.rs" or owner["package_id"] != info["package_id"]
            or owner["features"] or owner["target"]["edition"] != "2024"
            or system["package_id"] != abi["package_id"] or sorted(system["features"]) != abi["features"]
            or system["target"]["edition"] != abi["edition"]
            or tree_hash(Path(system["target"]["src_path"]).parent) != abi["original_sha256"]):
        raise ValueError("the release library or libc differs from the staged inputs")
    return args


def reject_wrong_address(ws, stub):
    bad = ws / "wrong"
    shutil.copytree(stub, bad)
    src = bad / "src/lib.rs"
    text = src.read_text()
    if text.count("!0usize") != 1:
        raise ValueError("missing all-ones pointer")
    src.write_text(text.replace("!0usize", "!1usize"))
    label = f"//{ws.name}/wrong:libc"
    result = bazel(label, check=False)
    actions = failures(result.stderr)
    if (not result.returncode or set(actions) != {label} or actions[label]["errors"] != 1
            or "proofs/Lib.antt:" not in result.stderr or "all_ones target.pointer_size" not in result.stderr):
        raise ValueError("unexpected response to wrong pointer address\n" + result.stderr)
    print("checked C headers and rejected MAP_FAILED off by one", flush=True)


def check_trace(text, injected):
    lines = text.splitlines()
    first, last = [i for i, line in enumerate(lines) if line.startswith("mmap(NULL, 0, ")]
    steps = iter(lines[first:last + 1])

    def mapped(size, *, reserve=False, guard=False, error=None):
        protection = "PROT_NONE" if guard else "PROT_READ|PROT_WRITE"
        flags = "MAP_PRIVATE|MAP_ANONYMOUS" + ("" if reserve else "|MAP_NORESERVE")
        call = f"mmap(NULL, {size}, {protection}, {flags}, -1, 0)"
        actual, separator, reply = next(steps).partition(" = ")
        if actual.strip() != call or not separator:
            raise ValueError((actual, call))
        if error:
            if not reply.startswith("-1 " + error + " ") or ("(INJECTED)" in reply) != (size == ODD):
                raise ValueError((call, reply))
            return None
        if not re.fullmatch("0x[0-9a-f]+", reply) or int(reply, 16) % PAGE:
            raise ValueError((call, reply))
        return int(reply, 16)

    def released(address, size):
        if size:
            line = next(steps)
            if not re.fullmatch(rf"munmap\({address:#x}, {size}\)\s+= 0", line):
                raise ValueError((line, hex(address), size))

    mapped(0, reserve=True, error="EINVAL")
    address = mapped(ODD, reserve=True, error="ENOMEM" if injected else None)
    if not injected:
        released(address, ODD)
    mapped(MAX, error="ENOMEM")
    hidden = 7 * PAGE + 99
    released(mapped(hidden, guard=True), hidden)
    for size in (PAGE, A, A + PAGE):
        released(mapped(size), size)
    for offset in range(0, A, PAGE):
        base = mapped(4 * A)
        start = base + (offset - base) % A
        end = start + 2 * A
        released(base, start - base)
        released(end, base + 4 * A - end)
        aligned = ((start + A - 1) // A) * A
        released(start, aligned - start)
        released(aligned + A, end - aligned - A)
        released(aligned, A)
    mapped(0, reserve=True, error="EINVAL")
    if next(steps, None) is not None or text.count("(INJECTED)") != int(injected):
        raise ValueError("extra operation")
    return sum(line.startswith("mmap(") for line in lines[:first + 2]), last - first + 1


def exercise(folder, programs, runtime):
    for name, binary in programs.items():
        symbols = subprocess.check_output(["nm", "-D", binary], text=True)
        if any(not re.search(rf"\bU {s}@GLIBC_2\.2\.5$", symbols, re.M) for s in ("mmap", "munmap")):
            raise ValueError("expected both glibc mapping calls")
        index = None
        for injected in (False, True):
            path = folder / (name + ".trace")
            extra = ["-e", f"inject=mmap:error=ENOMEM:when={index}"] if injected else []
            trace = ["strace", "-qq", "-yy", "-o", path, "-e", "trace=mmap,munmap,mprotect,mremap"]
            result = subprocess.run([*trace, *extra, binary], capture_output=True, timeout=60)
            text = path.read_text()
            if (result.returncode or result.stderr or result.stdout != f"512 {str(injected).lower()}\n".encode()
                    or f"<{runtime}>" not in text):
                raise ValueError((name, result))
            index, operations = check_trace(text, injected)
            print(name, "ENOMEM injected", injected, "checked", operations, "syscalls", flush=True)


def audit(info):
    if os.sysconf("SC_PAGE_SIZE") != PAGE or any(os.getenv(k) for k in ["LD_AUDIT", "LD_PRELOAD"]):
        raise ValueError("need 4 KiB pages and a clean loader environment")
    original = tree_hash(SOURCE)
    source = CLIENT.read_bytes()
    with (tempfile.TemporaryDirectory() as scratch,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="owner_") as workspace):
        folder = Path(scratch)
        abi, stub, owner, runtime = validated(info, folder)
        check_abi(abi)
        args = reference(info, abi)
        expected = {"libc": dict(abi, label=info["provider"]),
                    LIB: {"features": [], "edition": "2024", "label": info["owner"]}}
        programs = rust_programs(folder, LIB, PROGRAM, expected, stub, owner, source, args,
                                 prelude=b"extern crate bald_memory_advice as mem_owner;\n")
        reject_wrong_address(Path(workspace), stub)
        programs["rattle"] = rattle(Path(workspace), LIB, PROGRAM, expected, source, ("unix::mmap", "unix::munmap"))
        exercise(folder, programs, runtime)
        measure(programs, b"10000\n", args=["10000"])
        if ((abi, stub, owner, runtime) != validated(info, folder)
                or tree_hash(SOURCE) != original or source != CLIENT.read_bytes()):
            raise ValueError("mapping owner inputs changed")


if __name__ == "__main__":
    audit(stage())
