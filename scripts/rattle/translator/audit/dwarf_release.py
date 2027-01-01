"""Check the selected, independent validator release graph and generated codec packages."""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

import compression
import cpu
import dwarf_source as source
import memchr_release
import native_release
import ruzstd_inputs as upstream
from measure import digest
from research import bazel, failures
from verified import ROOT, TARGET, WORKSPACE, package, release_probe, tree_hash

ROOT_CRATE = "bald-validate-compression"
CODECS = {
    "memchr": ("memchr@2.8.3", ["alloc", "default", "std"], []),
    "adler2": ("adler2@2.0.1", [], []),
    "miniz_oxide": ("miniz_oxide@0.9.1", ["default", "with-alloc"], ["adler2"]),
    "ruzstd": ("ruzstd@0.8.3", ["default", "hash", "std"], ["twox_hash"]),
    "twox_hash": ("twox-hash@2.1.4", ["xxhash64"], []),
}
NAMES = ["bald_validate_compression", "bald_validate_elf", "bald_validate_invocation", "bald_validate_bindings",
         "memchr", "miniz_oxide", "ruzstd"]


def reviewed(read, plan, units, roots):
    """Check feature differences from the linker and the affected generation rules."""
    labels = {}
    for name, (package_id, features, deps) in CODECS.items():
        item = plan[name]
        unit = units[name]
        if (not unit["pkg_id"].endswith("#" + package_id) or unit["features"] != features
                or unit["pkg_id"] != item["package_id"] or item["features"] != features
                or item["cargo_profile"] != unit["profile"] or item["test_dependencies"]
                or not item["eligible"] or item["dependencies"] != deps
                or read("probes.json")[name] != {"stage": "passed MIR"}):
            raise ValueError(("changed validator dependency", name))
        path = package(item["label"], name)
        labels[name] = item["label"]
        if name in ("miniz_oxide", "adler2"):
            compression.same_sources(roots[name], path / "src", name == "miniz_oxide")
        if name in ("ruzstd", "twox_hash"):
            doc = item["transformations"][0]
            original = roots[name].parent / ("Readme.md" if name == "ruzstd" else "README.md")
            if (doc["rule"] != "relocate-input" or not doc["fixed_width_doc"] or doc["input"] != "../" + original.name
                    or doc["file"] != "lib.rs" or doc["output"] != "__ri/0" or digest(original) != doc["sha256"]
                    or digest(path / "src/__ri/0") != doc["sha256"]):
                raise ValueError("changed codec source include")
    buf = read("buffer-probe.json")
    helper = (ROOT / "src/buffers/library.rs").read_bytes()
    support = dict(library=buf["label"], implementation_sha256=sha256(helper).hexdigest())
    rewrite, = plan["miniz_oxide"]["transformations"]
    if (buf["status"] != {"stage": "passed MIR"} or (package(buf["label"], "rt_buf") / "src/lib.rs").read_bytes() != helper
            or rewrite["support"] != support or rewrite["rule"] != "slice conversions" or not rewrite["fixed_width"]
            or len(rewrite["sites"]) != 4 or plan["adler2"]["transformations"]
            or json.loads((package(labels["miniz_oxide"], "miniz_oxide") / "buffers.json").read_bytes()) != support):
        raise ValueError("review buffer conversions")
    # The validator selects only xxhash64, so no runtime detector or
    # vector support is selected for its content checksum.
    if len(plan["twox_hash"]["transformations"]) != 1 or roots["ruzstd"] != upstream.checked() / "src":
        raise ValueError("unexpected checksum dependency or ruzstd tree")
    edits = plan["ruzstd"]["transformations"]
    if Counter(e.get("rule", e.get("kind")) for e in edits) != {
            "build cfg": 1, "private mutable vector bounds": 1, "relocate-input": 1,
            "embed-bytes": 5, "locked test metadata": 1}:
        raise ValueError("changed ruzstd transformations")
    calls = {e.get("rule", e.get("kind")): e for e in edits}
    vector = calls["private mutable vector bounds"]
    config = calls["build cfg"]
    if (len(vector["sites"]) != 9 or vector["tracked_references"] or config["file"] != "decoding/ringbuffer.rs"
            or config["predicates"] != ['target_feature = "sse2"'] * 2):
        raise ValueError("unexpected vector or ring buffer edits")
    for mode, total, concrete in (("library", 2846, 51), ("test", 5189, 103)):
        info = vector[mode]
        if (info["calls"], info["conversions"], info["concrete"]) != (total, 11, concrete):
            raise ValueError(("review mutable vectors", mode))
    return labels | {"rt_buf": buf["label"]}


def select(report):
    manifest, read = release_probe(report, ROOT_CRATE)
    plan = read("plan.json")
    cargo = read("cargo-units.json")
    args = ["cargo", "build", "--offline", "--locked", "--lib", "--target", TARGET, "-p", ROOT_CRATE,
            "--release", "-Z", "unstable-options", "--unit-graph"]
    check = json.loads(subprocess.check_output(args, cwd=source.REPO, env=dict(os.environ, RUSTC_BOOTSTRAP="1")))
    if (plan["roots"] != [ROOT_CRATE] or plan["cargo_flags"] != ["--release"] or plan["target"] != TARGET
            or plan["action"] != "probe" or check != cargo or not read("cargo-build.json")["successful"]):
        raise ValueError("need the current validator release graph")
    root, = cargo["roots"]
    if cargo["units"][root]["target"]["name"] != ROOT_CRATE.replace("-", "_"):
        raise ValueError("unexpected validator target")
    units = {}
    for unit in cargo["units"]:
        if unit["platform"] == TARGET and unit["target"]["kind"] == ["lib"]:
            name = unit["target"]["name"]
            profile = unit["profile"]
            if (name in units or unit["mode"] != "build" or profile["name"] != "release"
                    or profile["debug_assertions"] or profile["overflow_checks"]):
                raise ValueError(("wrong validator library", name))
            units[name] = unit
    roots = {k: Path(u["target"]["src_path"]).parent for k, u in units.items()}
    needed = {k: dict(package_id=u["pkg_id"], features=u["features"], original_sha256=tree_hash(roots[k]))
              for k, u in units.items()}
    entries = plan["packages"]
    labels = reviewed(read, entries, units, roots)
    detector, _, feature = cpu.checked_unit(manifest, read, entries["memchr"], units["memchr"])
    vector = memchr_release.check_edits(entries["memchr"], read, feature)["vector"]
    return labels | {"rt_cpu": detector, "rt_simd": vector}, needed


def controls(work, needed, original, focused, bounded=None):
    flags, _, libraries = native_release.build([ROOT_CRATE], NAMES, expected=needed)
    stamp = {p: digest(p) for p in libraries}
    programs = {}
    clients = [("cargo", original), ("rust_input", focused)]
    if bounded is not None:
        clients.append(("rust_bounded", bounded))
    for name, code in clients:
        path = work / name
        subprocess.run([*flags, "--cap-lints=allow", "-", "-o", path], input=code.encode(), check=True)
        programs[name] = path
    if stamp != {p: digest(p) for p in libraries}:
        raise ValueError("validator build artifacts changed")
    return programs


def proof(stderr, labels, *, checked_sum=False):
    actions = failures(stderr)
    # Count test-only failures separately. The actual client must finish
    # its own theorem. Never accept an unknown infrastructure diagnostic.
    totals = {
        "rt_cpu": 3, "rt_buf": 2, "memchr": 68, "memchr.tests": 13, "miniz_oxide.tests": 2,
        "ruzstd": 16, "ruzstd.tests": 6,
    }
    if not checked_sum:
        totals.update({"twox_hash": 5, "twox_hash.tests": 5})
    expected = {labels[name.split(".")[0]] + ":" + name: n for name, n in totals.items()}
    if {target: record["errors"] for target, record in actions.items()} != expected:
        raise ValueError(("review validator library proof", actions))
    for key, record in actions.items():
        if record["unresolved_names"] != (["zstd"] if key.endswith(":ruzstd.tests") else []):
            raise ValueError(("unexpected unresolved name", key, record))
    return totals


def client(root, labels, code, *, checked_sum=False):
    # Some dependencies call the native CPU detector. Try an ordinary
    # library theorem without trusting any foreign calls. Only the separate
    # unproved executable links those calls.
    deps = json.dumps(["//library/std", *[labels[k] for k in ("miniz_oxide", "ruzstd", "memchr")]])
    for name, kind in (("checker", "library"), ("dwarf", "binary")):
        dst = root / name
        (dst / "src").mkdir(parents=True)
        unit = "lib" if kind == "library" else "main"
        (dst / "src" / (unit + ".rs")).write_text(code)
        extra = "" if kind == "library" else "o3=True, fallback=False, cc_deps=[], proved=False, "
        (dst / "BUILD.bazel").write_text(
            f'load("//bazel:rules.bzl", "rattle_{kind}")\n'
            f'rattle_{kind}(name="{name}", crate_edition="2024", const_eval=True, '
            f'debug_assertions=False, {extra}deps={deps})\n')
    stamp = tree_hash(root)
    destination = WORKSPACE / "bazel-bin" / root.name
    check = bazel(f"//{root.name}/checker", check=False)
    if not check.returncode:
        raise ValueError("review a successful dependency theorem before linking")
    refusals = proof(check.stderr, labels, checked_sum=checked_sum)
    path = destination / "checker"
    if not all((path / ("checker." + ext)).is_file() for ext in ("theorem", "tests.theorem", "typing")):
        raise ValueError("missing focused validator theorem or typing")
    program = destination / "dwarf/dwarf"
    build = bazel(f"//{root.name}/dwarf", check=False)
    if build.returncode:
        raise RuntimeError(build.stderr)
    if stamp != tree_hash(root) or program.with_suffix(".verdict").exists():
        raise ValueError("changed source or unexpected verdict")
    print(json.dumps(dict(source=sha256(code.encode()).hexdigest(), own_theorem=True, dependencies=refusals,
                          verdict=False, runtime="unproved"), sort_keys=True), flush=True)
    return program
