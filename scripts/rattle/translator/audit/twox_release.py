"""Exercise the complete generated checksum dependency and both SIMD paths."""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import cpu
from native_release import compiler
from research import bazel, failures
from vector_ops import arithmetic
from verified import TARGET, WORKSPACE, package, release_probe, single_release, tree_hash

DIR = Path(__file__).parent
REQUEST = "twox-hash@2.1.4"
FEATURES = ["alloc", "std", "xxhash3_128", "xxhash3_64", "xxhash64"]
LENGTHS = [*range(521), 1023, 1024, 1025, 2047, 2048, 2049, 4097, 4608]
ALIGNMENTS = [3, 4, 16, 17, 240, 241, 255, 256, 257, 512, 1023, 1024, 1025, 2051, 8193]
PARAMETERS = [17, 240, 241, 4096]


def inputs(run):
    entry, original, expected, read = single_release(run, REQUEST, "twox_hash", FEATURES)
    manifest = json.loads((run / "invocation.json").read_bytes())
    detector, simd = checked_unit(manifest, read, entry)
    return entry, original, expected, detector, simd


def consumer(run, request, root, folder, *, flags=()):
    """A release consumer with one direct dependency on the same hash library."""
    crate = root.replace("-", "_")
    manifest, read = release_probe(run, request, flags=flags)
    plan = read("plan.json")
    graph = read("cargo-units.json")
    names = {root, "twox_hash"}
    if (manifest["status"] != "succeeded" or plan["target"] != TARGET or plan["roots"] != [root]
            or plan["action"] != "probe" or plan["cargo_flags"] != ["--release", *flags]
            or set(plan["packages"]) != names
            or read("probes.json") != {k: {"stage": "passed MIR"} for k in names}):
        raise ValueError("expected both hash release units")
    entry = plan["packages"][root]
    dep = plan["packages"]["twox_hash"]
    if not entry["eligible"] or entry["dependencies"] != ["twox_hash"] or dep["dependencies"]:
        raise ValueError("unexpected dependency graph")
    parent, = graph["roots"]
    child = 1 - parent
    if len(graph["units"]) != 2 or parent not in (0, 1):
        raise ValueError("expected a two-unit release")
    main, dependency = graph["units"][parent], graph["units"][child]
    link, = main["dependencies"]
    if (link["index"] != child or link["extern_crate_name"] != "twox_hash" or dependency["dependencies"]
            or Path(main["target"]["src_path"]) != folder / "src/lib.rs"):
        raise ValueError("unexpected hash dependency")
    expected = {}
    for name, data, unit in [(crate, entry, main), ("twox_hash", dep, dependency)]:
        if (unit["platform"] != TARGET or unit["profile"]["name"] != "release" or unit["mode"] != "build"
                or unit["target"]["name"] != name or unit["features"] != data["features"]
                or unit["profile"] != data["cargo_profile"] or unit["pkg_id"] != data["package_id"]):
            raise ValueError(f"wrong release unit {name}")
        expected[name] = dict(package_id=unit["pkg_id"], features=unit["features"],
                              original_sha256=tree_hash(Path(unit["target"]["src_path"]).parent))
    source = package(entry["label"], crate)
    detector, simd = checked_unit(manifest, read, dep)
    return entry, source, dep["label"], expected, detector["label"], simd


def checked_unit(manifest, read, entry):
    if (not entry["eligible"] or sorted(entry["features"]) != FEATURES
            or not entry["package_id"].endswith("#" + REQUEST)
            or entry["cargo_profile"]["name"] != "release"):
        raise ValueError("review the checksum release unit")
    source = package(entry["label"], "twox_hash")
    edits = {x["rule"]: x for x in entry["transformations"]}
    if (len(edits) != len(entry["transformations"])
            or set(edits) != {"relocate-input", "shared slice wrapper",
                              "x86-64 target features", "nominal vector types"}
            or not edits["relocate-input"]["fixed_width_doc"]):
        raise ValueError("review the release transformations")
    view = edits["shared slice wrapper"]
    if (view["type"] != "::xxhash3::secret::Secret"
            or (view["slice"], view["size"], view["align"]) != ("[u8]", 16, 8)
            or not all(view[k]["constructors"] == 1 for k in ("library", "test"))
            or (view["library"]["observations"], view["test"]["observations"]) != (1034, 1649)):
        raise ValueError("changed shared slice representation or uses")
    vector = edits["nominal vector types"]
    package(vector["library"], "rt_simd")
    if (vector != json.loads((source / "vector-dependency.json").read_bytes())
            or read("vector-probe.json") != {"label": vector["library"], "status": {"stage": "passed MIR"}}):
        raise ValueError("invalid SIMD evidence")
    operations = vector["operations"]
    counts = {}
    controls = {}
    for prefix, bits in [("_mm", 128), ("_mm256", 256)]:
        for op, n in [("add_epi64", 2), ("mul_epu32", 1), ("shuffle_epi32", 1), ("srli_epi64", 1),
                      (f"xor_si{bits}", 1), (f"loadu_si{bits}", 3), (f"storeu_si{bits}", 1)]:
            counts[f"{prefix}_{op}"] = n
        controls[f"{prefix}_shuffle_epi32"] = [78]
        controls[f"{prefix}_srli_epi64"] = [32]
    for mode in ["library", "test"]:
        if operations[mode] != counts or operations["controls"][mode] != controls:
            raise ValueError(f"unexpected SIMD inventory in {mode}")
    feature = edits["x86-64 target features"]
    sites = Counter()
    for site in feature["sites"]:
        sites[site["kind"]] += len(site["owners"])
    if (feature != json.loads((source / "cpu-dependency.json").read_bytes())
            or feature["classification"] != "foreign" or feature["baseline"] != cpu.BASELINE
            or not feature["fixed_width"] or not feature["sse2"]["value"] or len(feature["sites"]) != 8
            or sites != {"attribute": 4, "constant SSE2 detection": 4, "std AVX2 detection": 4,
                         "private macro attribute": 8}):
        raise ValueError("changed feature selection")
    _, _, detector = cpu.archive(manifest, read, feature, sites)
    return detector, vector["library"]


def strict(label, detector, simd, *, consumer=None):
    bazel(simd)
    attempt = bazel(consumer or label, check=False)
    if not attempt.returncode:
        return dict(library_theorem=True)
    return diagnostics(label, detector, attempt.stderr)


def diagnostics(label, detector, diagnostic):
    actions = failures(diagnostic)
    allowed = {detector + ":rt_cpu", label + ":twox_hash", label + ":twox_hash.tests"}
    counts = Counter()
    for line in diagnostic.splitlines():
        if not line.startswith("error:"):
            continue
        if line in cpu.FOREIGN:
            counts["foreign"] += 1
        elif line == "error: no rule proves this statement: this makes or follows a raw pointer":
            counts["raw"] += 1
        elif line.endswith("has goals that proofs/ doesn't answer"):
            counts["unanswered"] += 1
        else:
            raise ValueError(f"unexpected proof failure {line}")
    if (not set(actions).issubset(allowed) or sum(x["errors"] for x in actions.values()) != sum(counts.values())
            or counts["foreign"] != actions.get(detector + ":rt_cpu", {}).get("errors", 0)):
        raise RuntimeError(f"review proof diagnostics {actions}")
    return dict(library_theorem=False, diagnostics=counts,
                actions={k.rsplit(":", 1)[-1]: v["errors"] for k, v in actions.items()})


def original(tmp, data, expected):
    flags = compiler([REQUEST], ["twox_hash"], expected={"twox_hash": expected})
    exe = tmp / "control"
    subprocess.run([*flags, "-", "-o", exe], input=data, check=True)
    return exe


def execute(command, force=None):
    env = dict(os.environ)
    env.pop("AUDIT_AVX2", None)
    if force is not None:
        env["AUDIT_AVX2"] = str(force)
    result = subprocess.run(command, capture_output=True, check=True, timeout=90, env=env)
    if result.stderr != (b"" if force is None else bytes([force])):
        raise ValueError(f"unexpected detector calls {result.stderr[:80]}")
    return result.stdout


def rows(output):
    pairs = [(n % 32, n, 9) for n in LENGTHS]
    pairs.extend((offset, n, 9) for offset in range(32) for n in ALIGNMENTS)
    pairs.extend((size, n, 6) for size in range(261) for n in PARAMETERS)
    for row, (left, right, words) in zip(output.splitlines(), pairs, strict=True):
        values = row.split()
        if (len(values) != words or not all(v.isdigit() for v in values)
                or (int(values[0]), int(values[1])) != (left, right)):
            raise ValueError(f"unexpected checksum output {row[:80]}")
    return len(pairs)


def packed(exe):
    listing = subprocess.check_output(["objdump", "-Cd", "--no-show-raw-insn", exe], text=True)
    evidence = {}
    for kind, width in [("avx2", 256), ("sse2", 128)]:
        function = f"twox_hash::xxhash3::large::{kind}::accumulate_{kind}"
        body, = re.findall(rf"^[0-9a-f]+ <{function}>:\n((?:[ \t].*\n)+)", listing, re.M)
        lines = [line.split(":", 1)[1].strip() for line in body.splitlines()]
        ops = lines[:lines.index("ret") + 1]
        if any(line.startswith(("call", "j", "loop")) for line in ops):
            raise ValueError(f"unexpected control flow in {function}")
        evidence[kind] = arithmetic("accumulate", width, ops)
    return evidence


def observed(text, path):
    # Restrict observations to the named specialized bodies. The Rattle
    # backend can also vectorize unrelated work using its AVX2 baseline.
    seen = Counter()
    name = ""
    for line in text.splitlines():
        if line.startswith("IN: "):
            name = line[4:]
        if not re.search(r"^0x[0-9a-f]+:\s+(?:[a-f0-9]{2}\s+)+v?pmuludq\s", line):
            continue
        for kind in ("avx2", "sse2"):
            # Rattle's readable path or rustc's v0 symbol with component lengths.
            if (name == f"twox_hash::xxhash3::large::{kind}::accumulate_{kind}"
                    or re.fullmatch(rf"twox_hash::xxhash3::streaming::.*::do_{kind}(?:#[0-9a-f]+)?", name)
                    or re.fullmatch(rf"_R\w+9twox_hash7xxhash35large4{kind}15accumulate_{kind}", name)
                    or re.fullmatch(rf"_R\w+9twox_hash(?:7xxhash39streaming\w+(?:5write|6finish)|"
                                    rf"1[01]xxhash3_(?:64|128)19impl_241_plus_bytes)7do_{kind}\w*", name)):
                if set(re.findall(r"%([xyz]mm)[0-9]+", line)) != {"ymm" if kind == "avx2" else "xmm"}:
                    raise ValueError(f"unexpected width in {name}")
                seen[kind] += 1
    if set(seen) != {path}:
        raise ValueError(f"expected {path} in specialized multiplication bodies, found {seen}")
    return seen[path]


def trace(tmp, reference, instrumented, output):
    qemu = shutil.which("qemu-x86_64")
    if not qemu:
        raise RuntimeError("qemu-x86_64 required for feature witnesses")
    log = tmp / "trace"
    result = {}
    for kind, exe in [("rust", reference), ("rattle", instrumented)]:
        for path, flag in [("avx2", 1), ("sse2", 0)]:
            model = "max,-avx2" if kind == "rust" and not flag else "max"
            log.unlink(missing_ok=True)
            command = [qemu, "-cpu", model, "-d", "in_asm", "-D", log, exe]
            if execute(command, flag if kind == "rattle" else None) != output:
                raise ValueError(f"{kind} {path} output changed under tracing")
            result[f"{kind}_{path}"] = observed(log.read_text(), path)
    return result


def main(run):
    checked = inputs(run)
    entry, _, expected, detector, simd = checked
    label = entry["label"]
    evidence = strict(label, detector["label"], simd)
    client = (DIR / "twox_client.rs").read_bytes()
    with (tempfile.TemporaryDirectory() as folder,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="checksum_") as stage):
        tmp = Path(folder)
        reference = original(tmp, client, expected)
        output = execute([reference])
        cases = rows(output)
        out = cpu.translated(Path(stage), label, client, True)
        programs = [(reference, None), (out / "queries", None), (out / "logged", 0), (out / "logged", 1)]
        for _ in range(2):
            for program, flag in programs:
                if execute([program], flag) != output:
                    raise ValueError(f"checksum comparison failed {program}, detector {flag}")
        instructions = packed(out / "queries")
        seen = trace(tmp, reference, out / "logged", output)
        stamp = tree_hash(Path(stage))
    if inputs(run) != checked:
        raise ValueError("changed checksum inputs")
    print(json.dumps(dict(**evidence, label=label, cases=cases, repetitions=2,
                          trace=seen, packed=instructions, runtime_build=stamp, execution="UNPROVED",
                          source=sha256(client).hexdigest(), output=sha256(output).hexdigest())))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
