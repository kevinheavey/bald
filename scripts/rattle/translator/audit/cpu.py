"""Check the generated CPU helper and instrument release clients."""
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from research import bazel, failures
from verified import TARGET, WORKSPACE, package, release_probe, tree_hash

REQUEST = "memchr@2.8.3"
DIR = Path(__file__).parent
RUST = ["rustc", "--edition=2024", "--target", TARGET, "-O", "-Cpanic=abort"]
BASELINE = ["sse2", "ssse3", "avx2"]
DETECTORS = ("bald_cpu_avx2", "bald_cpu_ssse3", "bald_cpu_avx512f")
FOREIGN = {f"error: a proved function uses `rt_cpu::{entry}`, which is foreign and unsafe"
           for entry in DETECTORS}


def inputs(path):
    manifest, read = release_probe(path, REQUEST)
    entry = read("plan.json")["packages"]["memchr"]
    unit, = read("cargo-units.json")["units"]
    return checked_unit(manifest, read, entry, unit)


def checked_unit(manifest, read, entry, unit):
    if (not entry["eligible"] or unit["platform"] != TARGET or unit["profile"]["name"] != "release"
            or unit["pkg_id"] != entry["package_id"] or not unit["pkg_id"].endswith("#" + REQUEST)
            or sorted(unit["features"]) != ["alloc", "default", "std"] or unit["features"] != entry["features"]):
        raise ValueError("unexpected Cargo unit for CPU test")
    source = package(entry["label"], "memchr")
    edit, = (t for t in entry["transformations"] if t.get("rule") == "x86-64 target features")
    if (edit != json.loads((source / "cpu-dependency.json").read_bytes()) or edit["classification"] != "foreign"
            or edit["baseline"] != BASELINE or not edit["fixed_width"]):
        raise ValueError("invalid CPU evidence")
    sites = edit["sites"]
    count = {kind: sum(len(s["owners"]) for s in sites if s["kind"] == kind)
             for kind in ("attribute", "private macro attribute", "std AVX2 detection")}
    if len(sites) != 39 or tuple(count.values()) != (33, 14, 4):
        raise ValueError(f"review target feature coverage {count}")
    return archive(manifest, read, edit, count)


def archive(manifest, read, edit, count):
    """Check the detector, its compiler, bindings and native object."""
    label = edit["library"]
    if read("cpu-probe.json") != {"label": label, "status": {"stage": "passed MIR"}}:
        raise ValueError("expected successful CPU helper MIR")
    folder = package(label, "rt_cpu")
    native = json.loads((folder / "native.json").read_bytes())
    if (native != edit["archive"] or native["target"] != TARGET or len(native["symbols"]) != len(DETECTORS) + 2
            or not native["requires_review"] or native["undefined"]
            or native["definitions"] != {name: "native.o" for name in DETECTORS}
            or native["rustc"] != manifest["tools"]["rustc"]
            or native["rustc"] != subprocess.check_output(["rustc", "-Vv"], text=True).strip()
            or sha256((folder / "native.a").read_bytes()).hexdigest() != native["sha256"]
            or sha256((folder / "src/lib.rs").read_bytes()).hexdigest() != native["bindings_sha256"]
            or sha256((folder / "host.rs").read_bytes()).hexdigest() != native["host_sha256"]):
        raise ValueError("unexpected CPU archive")
    return label, folder, dict(label=label, archive=native["sha256"], sites=count)


def detector_proof(detector):
    # This checks the three foreign calls in the detector. The dependent
    # libraries and clients do not acquire a verdict from it.
    result = bazel(detector, check=False)
    errors = [line for line in result.stderr.splitlines() if line.startswith("error:")]
    if not result.returncode or sorted(errors) != sorted(FOREIGN):
        raise RuntimeError("review CPU proof result\n" + result.stderr[-2000:])
    actions = failures(result.stderr)
    if set(actions) != {detector + ":rt_cpu"} or actions[detector + ":rt_cpu"]["errors"] != len(errors):
        raise ValueError("unexpected CPU proof action")
    return dict(blocked_by=detector, foreign=len(errors))


def translated(stage, label, source, logged, *, dependencies=()):
    """Build a runtime-only consumer with an optional detector interposer."""
    (stage / "src").mkdir()
    (stage / "src/main.rs").write_bytes(source)

    deps = json.dumps(["//library/std", label, *dependencies])

    def target(name, cc_deps):
        return (f'rattle_binary(name="{name}", crate_edition="2024", const_eval=True, debug_assertions=False, '
                f'o3=True, fallback=False, proved=False, cc_deps={cc_deps}, deps={deps})\n')

    build = 'load("//bazel:rules.bzl", "rattle_binary")\n'
    if logged:
        shutil.copyfile(DIR / "cpu_calls.c", stage / "cpu_calls.c")
        build += ('load("@rules_cc//cc:cc_library.bzl", "cc_library")\n'
                  'cc_library(name="flags", srcs=["cpu_calls.c"], alwayslink=True, '
                  'linkopts=["-Wl,--wrap=bald_cpu_avx2","-Wl,--wrap=bald_cpu_ssse3","-Wl,--wrap=bald_cpu_avx512f"])\n'
                  + target("logged", '[":flags"]'))
    (stage / "BUILD.bazel").write_text(build + target("queries", "[]"))
    stamp = tree_hash(stage)
    result = bazel(f"//{stage.name}:all", check=False)
    out = WORKSPACE / "bazel-bin" / stage.name
    names = ["queries", "logged"] if logged else ["queries"]
    if (result.returncode or stamp != tree_hash(stage)
            or not all((out / (name + ".unproved")).is_file() for name in names)):
        raise RuntimeError(result.stderr[-4800:])
    return out


def native_check(tmp, folder):
    exe = tmp / "native"
    subprocess.run([*RUST, DIR / "cpu_native.rs", f"-Clink-arg={folder / 'native.a'}", "-o", exe], check=True)
    if subprocess.check_output([exe]) not in (b"1 1 0\n", b"1 1 1\n"):
        raise ValueError("missing AVX2 or SSSE3 on the Rattle host")
    qemu = shutil.which("qemu-x86_64")
    if not qemu:
        raise RuntimeError("CPU audit requires qemu-x86_64 for isolated baseline checks")
    results = {}
    for cpu, expected in {"qemu64": (0, 0, 0), "max,-avx2": (0, 1, 0), "max,-xsave": (0, 1, 0),
                          "max,-avx": (0, 1, 0), "max,-ssse3": (1, 0, 0), "max": (1, 1, 0)}.items():
        # Only the native detector and its independent Rust reference run
        # on these machines. Stock Rattle cannot target the older CPUs.
        found = subprocess.check_output([qemu, "-cpu", cpu, exe])
        if found != ("%d %d %d\n" % expected).encode():
            raise RuntimeError(f"unexpected detection on {cpu}: {found!r}")
        results[cpu] = dict(zip(DETECTORS, expected, strict=True))
    return results


def clients(tmp, stage, label):
    strict = bazel(label, check=False)
    errors = [line for line in strict.stderr.splitlines() if line.startswith("error:")]
    if not strict.returncode or sorted(errors) != sorted(FOREIGN):
        raise RuntimeError(f"review CPU contract result\n{strict.stderr[-2500:]}")
    src = (DIR / "cpu_client.rs").read_bytes()
    if src.count(b"::rt_cpu::detected!") != len(DETECTORS):
        raise ValueError("unexpected detection client")
    client = tmp / "client.rs"
    client.write_bytes(src.replace(b"::rt_cpu::detected!", b"std::is_x86_feature_detected!"))
    subprocess.run([*RUST, client, "-o", tmp / "direct"], check=True)
    expected = subprocess.check_output([tmp / "direct"])
    if expected not in (b"1025 1025 0\n", b"1025 1025 1025\n"):
        raise RuntimeError(f"unexpected Rust result {expected!r}")
    out = translated(stage, label, src, True)
    stamp = tree_hash(stage)
    # Interpose the detectors only in this counter program. The test never
    # selects machine instructions based on the injected results.
    cases = [("queries", ("", "", "")), ("logged", ("", "", ""))]
    cases.extend(("logged", values) for values in product("012", repeat=len(DETECTORS)))
    keys = ["AUDIT_" + entry.removeprefix("bald_cpu_").upper() for entry in DETECTORS]
    host = tuple("1" if count == b"1025" else "0" for count in expected.split())
    for _ in range(2):
        for name, values in cases:
            env = dict(os.environ, **dict(zip(keys, values, strict=True)))
            run = subprocess.run([out / name], capture_output=True, check=True, env=env)
            answers = [v or h for v, h in zip(values, host, strict=True)]
            want = b" ".join(b"1025" if v == "1" else b"0" for v in answers) + b"\n"
            log = b"" if name == "queries" else bytes(
                tag | int(v) for tag, v in zip((0, 128, 64), answers, strict=True))
            if run.stdout != want or run.stderr != log:
                raise ValueError(f"detector mismatch {name} {values}: {run.stdout!r} {run.stderr[:20]!r}")
    return dict(client_sha256=sha256(src).hexdigest(), build_sha256=stamp, verdict=False,
                queries_per_feature=1025, cold_calls_per_feature=1, warm_calls=0, cases=len(cases), repetitions=2)


def main(run):
    label, folder, result = inputs(run)
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="cpu_") as stage:
        result["emulated"] = native_check(Path(tmp), folder)
        result.update(clients(Path(tmp), Path(stage), label))
    if folder != package(label, "rt_cpu"):
        raise ValueError("changed CPU helper")
    print(json.dumps(result))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
