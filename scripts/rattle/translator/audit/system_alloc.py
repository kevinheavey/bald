"""Exercise the same generated allocator from a Rust caller and Rattle."""
from hashlib import sha256
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

from hash_groups import REQUEST
from research import bazel, failures
from verified import ROOT, TARGET, WORKSPACE, package, release_probe, tree_hash


CLIENT = ROOT / "fixtures/system.rs"
MONITOR = Path(__file__).with_name("allocator_requests.c")
WRAP = "-Wl,--wrap=malloc,--wrap=calloc,--wrap=posix_memalign,--wrap=realloc"
ENTRY = {"bald_system_" + s for s in ["allocate", "zeroed", "free", "resize"]}


def inputs(run):
    manifest, read = release_probe(run, REQUEST)
    entry = read("plan.json")["packages"]["allocator_api2"]
    label, folder, archive = checked_unit(manifest, read, entry)
    return label, folder, CLIENT.read_bytes(), archive


def checked_unit(manifest, read, entry):
    """Accept the same native archive from an independent application capture."""
    if not entry["package_id"].endswith("#allocator-api2@0.2.21"):
        raise ValueError("changed allocator package")
    return checked_system(manifest, read, entry, "allocator_api2")


def checked_system(manifest, read, entry, crate):
    unit = package(entry["label"], crate)
    edit, = [e for e in entry["transformations"] if e.get("rule") == "system allocator bindings"]
    if (edit != json.loads((unit / "system-dependency.json").read_bytes()) or edit["classification"] != "foreign"
            or not entry["eligible"]):
        raise ValueError("changed System evidence")
    label = edit["library"]
    if read("system-probe.json") != {"label": label, "status": {"stage": "passed MIR"}}:
        raise ValueError("allocator bridge did not pass MIR")
    folder = package(label, "rt_system")
    native = json.loads((folder / "native.json").read_bytes())
    toolchain = manifest["tools"]["rustc"]
    if native["rustc"] != toolchain or toolchain != subprocess.check_output(["rustc", "-Vv"], text=True).strip():
        raise ValueError("System bridge and reference compiler disagree")
    if (native != edit["archive"] or native["target"] != TARGET or set(native["definitions"]) != ENTRY
            or set(native["symbols"]) != ENTRY or not native["requires_review"]
            or native["undefined"] != ["calloc", "free", "malloc", "memcpy", "memset", "posix_memalign", "realloc"]
            or sha256((folder / "native.a").read_bytes()).hexdigest() != native["sha256"]
            or sha256((folder / "src/lib.rs").read_bytes()).hexdigest() != native["bindings_sha256"]
            or sha256((folder / "host.rs").read_bytes()).hexdigest() != native["host_sha256"]):
        raise ValueError("invalid archive metadata")
    return label, folder, native["sha256"]


def rust_clients(folder, tmp, src, monitor):
    common = ["rustc", "--edition=2024", "--target", TARGET, "-O", "-Cpanic=abort"]
    client = tmp / "client.rs"
    direct = tmp / "direct"
    abi = tmp / "through_abi"
    lib = tmp / "librt_system.rlib"
    if src.count(b"use rt_system::") != 1:
        raise ValueError("changed client imports")
    client.write_bytes(src.replace(b"use rt_system::", b"use std::alloc::"))
    wrapper = tmp / "requests.o"
    subprocess.run(["cc", "-O2", "-fPIC", "-Wall", "-Wextra", "-Werror", "-c", "-x", "c",
                    "-", "-o", wrapper], input=monitor, check=True)
    instrument = [f"-Clink-arg={wrapper}", f"-Clink-arg={WRAP}"]
    subprocess.run([*common, client, "-o", direct], check=True)
    subprocess.run([*common, client, *instrument, "-o", direct.with_suffix(".log")], check=True)
    client.write_bytes(src)
    subprocess.run([*common, "--crate-type=rlib", "--crate-name=rt_system", folder / "src/lib.rs",
                    "-o", lib], check=True)
    link = [*common, client, "--extern", f"rt_system={lib}", f"-Clink-arg={folder / 'native.a'}"]
    subprocess.run([*link, "-o", abi], check=True)
    subprocess.run([*link, *instrument, "-o", abi.with_suffix(".log")], check=True)
    return direct, abi


def system_proof(label):
    # No axioms. Require exactly the known unsafe imports to block the
    # theorem before a separate runtime-only build.
    result = bazel(label, check=False)
    errors = [s for s in result.stderr.splitlines() if s.startswith("error:")]
    expected = {f"error: a proved function uses `rt_system::{item}`, which is foreign and unsafe"
                for item in ENTRY}
    if result.returncode == 0 or len(errors) != len(ENTRY) or set(errors) != expected:
        raise RuntimeError(f"review the strict System result\n{result.stderr[-3000:]}")
    actions = failures(result.stderr)
    if set(actions) != {label + ":rt_system"} or actions[label + ":rt_system"]["errors"] != len(errors):
        raise ValueError("unexpected System proof action")
    return result.stderr


def rattle_client(stage, label, data, monitor):
    system_proof(label)
    (stage / "src").mkdir()
    (stage / "src/main.rs").write_bytes(data)
    (stage / MONITOR.name).write_bytes(monitor)
    def target(name, deps):
        return (f'rattle_binary(name="{name}", crate_edition="2024", const_eval=True, debug_assertions=False, '
                f'o3=True, fallback=False, proved=False, cc_deps={deps}, deps=["//library/std", "{label}"])\n')

    (stage / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_binary")\n'
        'load("@rules_cc//cc:cc_library.bzl", "cc_library")\n'
        f'cc_library(name="requests", srcs=["{MONITOR.name}"], alwayslink=True, linkopts=["{WRAP}"])\n'
        + target("allocations", "[]") + target("logged", '[":requests"]'))
    stamp = tree_hash(stage)
    for name in ("allocations", "logged"):
        result = bazel(f"//{stage.name}:{name}", check=False)
        if result.returncode or stamp != tree_hash(stage):
            raise RuntimeError(f"failed System runtime build\n{result.stderr[-3000:]}")
    return WORKSPACE / "bazel-bin" / stage.name


def requests(exe):
    result = subprocess.run([exe], capture_output=True, check=True)
    actual = list(struct.iter_unpack("<QQQ", result.stderr))
    huge = 1 << 59
    expected = []
    for power in range(17):
        # Linux x86-64 System uses malloc, calloc and realloc up to MIN_ALIGN.
        # Larger alignments take posix_memalign, including realloc fallback.
        if power <= 4:
            expected.extend([(1, huge, 0), (2, huge, 1), (3, huge, 1)])
        else:
            expected.extend([(4, 1 << power, huge)] * 3)
    if actual != expected or result.stdout != b"272\n":
        raise ValueError(f"wrong failing allocator requests from {exe}: {actual}")
    return sha256(result.stderr).hexdigest()


def observe(exe, tmp):
    trace = tmp / "syscalls"
    for cmd in ([exe], ["strace", "-q", "-f", "-e", "trace=mmap", "-o", trace, exe]):
        run = subprocess.run(cmd, capture_output=True)
        if run.returncode or run.stderr or run.stdout != b"272\n":
            raise RuntimeError(f"invalid allocator result {exe} {run!r}")
    # x86-64 cannot represent a contiguous 2**59-byte user mapping. Require
    # real failed mappings even for the optimized Rust control. glibc can
    # make more than one request while servicing one allocation.
    failed = [int(n) for n in re.findall(r"mmap\(NULL, (\d+), .* = -1 ENOMEM", trace.read_text())
              if int(n) >= 2 ** 59]
    if len(failed) != 2 * 3 * 17:
        raise ValueError("review the glibc mmap retry sequence")
    return failed


def main(run):
    label, folder, src, digest = inputs(run)
    with (tempfile.TemporaryDirectory() as temp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="system_check_") as stage):
        tmp = Path(temp)
        monitor = MONITOR.read_bytes()
        direct, abi = rust_clients(folder, tmp, src, monitor)
        base = rattle_client(Path(stage), label, src, monitor)
        rattle = base / "allocations"
        traces = [observe(exe, tmp) for exe in (direct, abi, rattle)]
        # Primary attempts match exactly. For the second request, glibc
        # can round up another page after a failed brk, even between Rust
        # controls with a different amount of live heap storage.
        retries = {}
        for name, trace in zip(["rust_abi", "rattle"], traces[1:]):
            if trace[::2] != traces[0][::2]:
                raise ValueError("different primary mapping requests")
            delta = [a-b for a,b in zip(trace[1::2], traces[0][1::2])]
            if any(n not in (-4096, 0, 4096) for n in delta):
                raise ValueError("unexpected glibc fallback size")
            retries[name] = {i: n for i,n in enumerate(delta) if n}
        logged = [requests(exe) for exe in (direct.with_suffix(".log"), abi.with_suffix(".log"), base / "logged")]
        if len(set(logged)) != 1:
            raise ValueError("different libc request sequences")
        if inputs(run) != (label, folder, src, digest) or MONITOR.read_bytes() != monitor:
            raise ValueError("System inputs changed")
        print(json.dumps(dict(label=label, archive=digest, client=sha256(src).hexdigest(),
                              callers=["direct", "rust_abi", "rattle"], repetitions=2, layouts=272,
                              failed_mmaps=len(traces[0]), failure_calls=51, verdict=False,
                              retry_byte_deltas=retries, requests=logged[0], monitor=sha256(monitor).hexdigest(),
                              unsafe_imports=sorted(ENTRY))))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
