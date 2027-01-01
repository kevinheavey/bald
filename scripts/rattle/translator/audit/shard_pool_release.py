"""Bind the direct decompression client to a single release closure."""
import json
from pathlib import Path
import subprocess

import application
import automatic_iterators
from measure import digest
import native_compression
from research import bazel
import shard_pool_source as source
import shard_release as release
from verified import ROOT, TARGET, WORKSPACE, completed, package, tree_hash
import volatile_pool as pool
import zlib_release

DIRECT = [
    "anyhow", "bald-binary-read", "bald-elf-abi", "bald-elf-types", "bald-error", "bald-par",
    "libdeflater", "memchr", "miniz_oxide", "rayon", "rustc_hash", "ruzstd", "zlib_rs", "zstd_safe",
    "adler2", "bald-reloc-wire", "bald-elf-byteorder", "bald-elf-loongarch", "bald-error-core", "bytemuck",
]
HELPERS = {
    "twox_hash": ["cpu", "vector"], "memchr": ["cpu", "vector"], "bytemuck": ["vector"],
    "bald-env": ["command"], "either": ["dispatch"], "crossbeam_deque": ["volatile"],
}


def artifacts(entries):
    """Require exactly the direct and transitive links in the generated BUILD files."""
    tools = {}
    for key, entry in entries.items():
        path = package(entry["label"], key.replace("-", "_"))
        needed = [entries[name]["label"] for name in entry["dependencies"]]
        extra = {p.name.removesuffix("-dependency.json"): p for p in path.glob("*-dependency.json")}
        if sorted(extra) != HELPERS.get(key, []):
            raise ValueError(("changed auxiliary inputs", key))
        for name, record in extra.items():
            label = json.loads(record.read_bytes())["library"]
            package(label, "rt_simd" if name == "vector" else "rt_" + name)
            if tools.setdefault(name, label) != label:
                raise ValueError(("different helper", name))
            needed.append(label)
        if key == "miniz_oxide":
            edit, = entry["transformations"]
            label = edit["support"]["library"]
            library = package(label, "rt_buf") / "src/lib.rs"
            if (edit["rule"] != "slice conversions"
                    or library.read_bytes() != (ROOT / "src/buffers/library.rs").read_bytes()
                    or edit["support"]["implementation_sha256"] != digest(library)):
                raise ValueError("review the miniz slice conversions")
            needed.append(label)
            tools["buffer"] = label
        application.check_deps(path, needed)
    return tools


def closure(entries, required, report, probes, cargo):
    expected = report["expected_units"]
    all_units = application.target_units(cargo, expected)
    if ({key.replace("-", "_") for key in entries} != set(required)
            or report["comparison"]["units"] != len(expected) or set(probes) != set(report["labels"])):
        raise ValueError("incomplete compression reach")
    checked = {}
    pending = list(DIRECT)
    while pending:
        key = pending.pop()
        if key in checked:
            continue
        name = key.replace("-", "_")
        record = required[name]
        row = entries[key]
        library = all_units[name]
        children = [cargo["units"][e["index"]] for e in library["dependencies"]]
        targets = {u["target"]["name"]: u["pkg_id"] for u in children
                   if u["platform"] == TARGET and u["target"]["kind"] == ["lib"]}
        deps = row["dependencies"]
        if (record != expected[name] or not row["eligible"] or row["blocked_by"] or row["blockers"]
                or row["package_id"] != record["package_id"] or row["features"] != record["features"]
                or row["cargo_profile"] != record["profile"] or record["profile"]["name"] != "release"
                or probes[key] != {"stage": "passed MIR"} or row["label"] != report["labels"][key]
                or not row["label"] or deps != sorted(set(deps))
                or targets != {d.replace("-", "_"): entries[d]["package_id"] for d in deps}):
            raise ValueError(("unexpected compression dependency", key))
        checked[key] = row
        pending.extend(deps)
    for name, deps in automatic_iterators.GRAPH.items():
        if checked[name]["dependencies"] != deps or checked[name]["features"] != pool.FEATURES.get(name, []):
            raise ValueError(("different scheduler", name))
    return checked


def inputs(run):
    manifest, read = completed(run, ["reach", "bald", *release.ROOTS, "--release"])
    report, plan = read("report.json"), read("plan.json")
    if (not report["validated"] or report["application"] != "bald" or report["target"] != TARGET
            or report["flags"] != ["--release", "--bin", "bald"] or not report["comparison"]["retained_references"]
            or plan["target"] != TARGET or plan["roots"] != release.ROOTS or plan["cargo_flags"] != report["flags"]
            or plan["scope"] != dict(application="bald", report="report.json", reusable_libraries=False)):
        raise ValueError("need the reduced application release and its Cargo target graph")
    required = release.required_libraries(report)
    entries = closure(plan["packages"], required, report, read("probes.json"), read("cargo-units.json"))
    helpers = artifacts(entries)
    if read("buffer-probe.json") != {"label": helpers["buffer"], "status": {"stage": "passed MIR"}}:
        raise ValueError("missing slice support probe")
    _, helper, archive = pool.check_dependencies(read, entries, manifest["tools"]["rustc"])
    if helpers["volatile"] != helper:
        raise ValueError("unexpected native queue")
    automatic_iterators.rules(entries["rayon"], package(entries["rayon"]["label"], "rayon"))
    checksum = required["zlib_rs"]
    if {key: checksum[key] for key in zlib_release.EXPECTED["zlib_rs"]} != zlib_release.EXPECTED["zlib_rs"]:
        raise ValueError("unexpected release checksum")
    zlib_release.check_inputs(entries["zlib_rs"]["label"], Path(checksum["source"]).parent, entries["zlib_rs"])
    native_compression.byte_sinks(package(entries["zstd_safe"]["label"], "zstd_safe"), entries["zstd_safe"])
    native = {"volatile": archive}
    for key in ("libdeflate_sys", "zstd_sys"):
        root = package(entries[key]["label"], key)
        summary = native_compression.inventory(json.loads((root / "native.json").read_bytes()), key)
        native[key] = digest(root / "native.a")
        if native[key] != summary["archive"]:
            raise ValueError(("different native archive", key))
    labels = {k: v["label"] for k, v in entries.items()}
    print("compression inputs", json.dumps(dict(artifacts=len(labels), native=native, helpers=helpers),
                                           sort_keys=True), flush=True)
    return required, labels, helper


def controls(work, args, objects, original, direct):
    before = {p: digest(p) for p in objects}
    flags = ['--cfg=feature="native-zlib"', '--cfg=feature="native-zstd"', "--cap-lints=allow"]
    programs = {}
    for name, src in [("cargo", original), ("rust_pool", direct)]:
        path = work / name
        subprocess.run([*args, *flags, "-", "-o", path], input=src.encode(), check=True)
        programs[name] = path
    if before != {p: digest(p) for p in objects}:
        raise ValueError("changed reference libraries")
    return programs


def check_worker_program(path, be64=False):
    sections, symbols = (subprocess.check_output(["objdump", flag, path], text=True) for flag in ["-h", "-t"])
    pool.check_linked(path.read_bytes(), sections, symbols)
    names = {row.split()[-1] for row in symbols.splitlines() if ".rattle.text" in row}
    for function in ["rayon_core::registry::main_loop", "bald_par::impl-Par::install::closure-1::FnOnce::call_once",
                     "parcodec::sharded_zlib", "parcodec::sharded_zstd", "parcodec::deflate_piece",
                     "zlib_rs::adler32::avx2::adler32_avx2", "zlib_rs::adler32::adler32_combine",
                     "zlib_rs::inflate::inflate_fast_help_avx2", "parcodec::sections::parse_for_link",
                     "bald_elf_arm::encode::read"]:
        if function not in names:
            raise ValueError(("missing translated function", function))
    if be64:
        for function in ("plan", "keeps", "swap_image", "swap_section", "transcode"):
            if f"parcodec::be64::{function}" not in names:
                raise ValueError(("missing BE64 translation", function))
        if sum(n.startswith("parcodec::be64::partial#") and "." not in n for n in names) != 2:
            raise ValueError("missing BE64 deduplicating retry")
    if any(word in symbols for word in ("shards_execute", "libhost.so")):
        raise ValueError("unexpected native worker bridge")


def stage(root, src, labels):
    (root / "src").mkdir()
    outputs = native_compression.byte_sinks(package(labels["zstd_safe"], "zstd_safe"))
    (root / "src/main.rs").write_text(native_compression.slice_calls(src, outputs))
    deps = json.dumps(["//library/std", *(labels[name] for name in DIRECT)])
    settings = ('crate_edition="2024", crate_features=["native-zlib", "native-zstd"], '
                f'const_eval=True, debug_assertions=False, cc_deps=[], deps={deps}')
    (root / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_binary", "rattle_library")\n'
        f'rattle_library(name="checked_pool", root="src/main.rs", {settings})\n'
        f'rattle_binary(name="parcodec", {settings}, foreign_stack=2*1024*1024, '
        'proved=False, o3=True, fallback=False)\n')


def client(root, src, labels, helper, be64=False):
    # Establish precise dependency refusals first. The whole Rayon
    # contracts action alone can exceed the available proof memory.
    # Neither an OOM nor an analysis failure is a proof result.
    for label in (helper, labels["zlib_rs"]):
        attempt = bazel(label, check=False)
        if not attempt.returncode:
            raise ValueError(("review new dependency theorem", label))
        if label == helper:
            pool.check_proof(label, attempt.stderr)
        else:
            zlib_release.check_diagnostics(label, attempt.stderr)
        print("dependency theorem refused", label, flush=True)
    stage(root, src, labels)
    stamp = tree_hash(root)
    result = bazel(f"//{root.name}:parcodec", check=False)
    if result.returncode:
        raise RuntimeError(result.stderr)
    exe = WORKSPACE / "bazel-bin" / root.name / "parcodec"
    if (tree_hash(root) != stamp or not exe.with_suffix(".unproved").is_file()
            or exe.with_suffix(".verdict").exists()):
        raise ValueError("wrong proof mode or client")
    check_worker_program(exe, be64)
    print("unproved translated pool client", stamp, "executable", digest(exe), flush=True)
    return exe
