"""Check the PE and ELF unit tests beyond the small byte-string graph.

Both builds use fresh directories. A Cargo test of just these
libraries changes feature unification in shared dependencies. Include
the additional roots needed to get exactly the application selection,
then run the unit suites and related integration targets.
"""
import json
import os
from pathlib import Path
import subprocess
import tempfile

import byte_program
from byte_program import REPO, TARGET, executable_hash
from verified import tree_hash


LIBRARIES = {
    "bald_pe_write_types": 6,
    "bald_pe_write_exports": 8,
    "bald_pe_dll_import": 14,
    "bald_layout_dyn_strings": 3,
    "bald_layout_version_checks": 2,
    "bald_resolve_symver": 1,
    "bald_pe_arm64ec_imports": 1,
    "bald_pe_coff_symtab": 6,
    "bald_pe_image_metadata": 2,
    "bald_pe_incr_root_record": 2,
    "bald_pe_map": 4,
    "bald_pe_section_gc": 7,
    "bald_pe_section_order": 4,
    "bald_pe_section_plan": 2,
    "bald_pe_write_plan": 6,
}
INTEGRATION = {
    "definitions": ("bald_layout_dyn_strings", 9),
    "loader_audits": ("bald_layout_dyn_strings", 2),
    "strings": ("bald_layout_dyn_strings", 3),
    "lto_weak": ("bald_pe_write_exports", 1),
    "request_order": ("bald_pe_write_exports", 2),
    "native_paths": ("bald_args_pe", 1),
    "audit34_lldlinkopts": ("bald_args_pe_options", 1),
    "function_padding": ("bald_args_pe_options", 1),
    "relocation_policy": ("bald_args_pe_options", 1),
    "shared_names": ("bald_args_pe_options", 1),
    "filters": ("bald_pe_coff_symtab", 5),
    "import_dedup": ("bald_pe_coff_symtab", 1),
    "range_thunks": ("bald_pe_coff_symtab", 1),
    "symbols": ("bald_pe_image_layout", 2),
    "pdb_names": ("bald_pe_map", 1),
    "absolute": ("bald_pe_resolve_target", 1),
    "discarded": ("bald_pe_resolve_target", 1),
    "import_rva": ("bald_pe_resolve_target", 1),
    "absolute_policy": ("bald_pe_section_icf", 1),
    "gnu_members": ("bald_pe_section_order", 1),
    "section_numbers": ("bald_pe_write_plan", 1),
    "direct_provider_overlap": ("bald_pe_write_symbols", 1),
    "empty_import_namespace": ("bald_pe_write_symbols", 2),
    "pseudo_merge": ("bald_pe_pseudo_reloc", 1),
}
HELPERS = {
    "bald_test_support_par": {"bald_par", "rayon", "nix"},
    "bald_test_support_pe_prepared": {"bald_pe_import", "bald_pe_write_plan", "bald_pe_write_prepare",
                                      "bald_pe_write_types"},
}
CASES = {**LIBRARIES, **{name: count for name, (_, count) in INTEGRATION.items()}}
ROOTS = [n.replace("_", "-") for n in LIBRARIES.keys() | {parent for parent, _ in INTEGRATION.values()}] + [
    "bald-debug-compress", "bald-output-lease", "bald-subprocess", "bald-output-retain-sparse",
    "bald-output-prepare", "bald-input-decompress", "bald-jobserver-unix",
]
FEATURES = "bald-input-decompress/native-zlib,bald-input-decompress/native-zstd,bald-debug-compress/native-zstd"
TESTS = ["cargo", "test", "--lib", "--no-run", "--locked", "--release", "--target", TARGET,
         "--features", FEATURES, *(arg for package in sorted(ROOTS) for arg in ["-p", package]),
         *(arg for name in INTEGRATION for arg in ["--test", name])]


def graph(command):
    output = subprocess.check_output([*command, "-Z", "unstable-options", "--unit-graph"],
                                     cwd=REPO, env=dict(os.environ, RUSTC_BOOTSTRAP="1", CARGO_INCREMENTAL="0"))
    return json.loads(output)["units"]


def key(name, test):
    return name + (".test" if test else "")


def edges(graph, unit):
    """Use identities, not Cargo's graph-local indices, to compare direct imports."""
    result = set()
    for edge in unit["dependencies"]:
        index = edge["index"]
        if type(index) is not int or not 0 <= index < len(graph):
            raise ValueError("invalid Cargo edge")
        dep = graph[index]
        result.add((edge["extern_crate_name"], dep["pkg_id"], dep["mode"], dep["platform"],
                    tuple(dep["target"]["kind"]), tuple(dep["features"])))
    if len(result) != len(unit["dependencies"]):
        raise ValueError("duplicate Cargo edge")
    return result


def validate(units, release, tests):
    """Every release library has to keep all its original inputs, including its profile."""
    def target_library(unit):
        return unit["platform"] == TARGET and unit["target"]["kind"] == ["lib"]

    def inputs(unit):
        return {field: unit[field] for field in ["pkg_id", "features", "profile", "target"]}

    normal = {u["target"]["name"]: u for u in release if target_library(u) and u["mode"] == "build"}
    if normal.keys() != units.keys() - {"bald"}:
        raise ValueError("unexpected application libraries")
    expected = {}
    for u in tests:
        integration = u["platform"] == TARGET and u["target"]["kind"] == ["test"]
        if not target_library(u) and not integration:
            continue
        name = u["target"]["name"]
        source = Path(u["target"]["src_path"])
        ident = key(name, u["mode"] == "test")
        if ident in expected or u["mode"] not in {"build", "test"}:
            raise ValueError(f"unexpected Cargo test unit {ident}")
        if integration:
            parent = INTEGRATION[name][0]
            library = normal[parent]
            want = Path(library["target"]["src_path"]).parents[1] / "tests" / (name + ".rs")
            if (source != want or source.is_symlink() or u["mode"] != "test"
                    or any(u[field] != library[field] for field in ("pkg_id", "profile", "features"))
                    or not edges(release, library) <= edges(tests, u)
                    or not any(d["extern_crate_name"] == parent and tests[d["index"]]["pkg_id"] == u["pkg_id"]
                               for d in u["dependencies"])):
                raise ValueError(f"changed integration target {name}")
        elif name in HELPERS:
            helper = REPO / "crates" / name.replace("_", "-")
            dependencies = edges(tests, u)
            if (name in normal or u["mode"] != "build" or source != helper / "src/lib.rs" or u["features"]
                    or u["profile"]["name"] != "release" or {d[0] for d in dependencies} != HELPERS[name]
                    or any(d != (d[0], normal[d[0]]["pkg_id"], "build", TARGET, ("lib",),
                                 tuple(normal[d[0]]["features"])) for d in dependencies)
                    or u["pkg_id"] != "path+" + helper.as_uri() + "#1.0.0"):
                raise ValueError("changed private test helper")
        elif (name not in normal or inputs(normal[name]) != inputs(u) or units[name]["package_id"] != u["pkg_id"]
              or units[name]["features"] != u["features"] or units[name]["profile"] != u["profile"]["name"]
              or tree_hash(source.parent) != units[name]["original_sha256"]):
            raise ValueError(f"different release input for {ident}")
        else:
            required = edges(release, normal[name])
            actual = edges(tests, u)
            if not required <= actual or (u["mode"] == "build" and actual != required):
                raise ValueError(f"changed direct imports for {ident}")
        expected[ident] = dict(package_id=u["pkg_id"], features=u["features"], src_path=str(source), kind=u["target"]["kind"],
                               sha256=tree_hash(source.parent))
    roots = {key(name.replace("-", "_"), True) for name in ROOTS}
    roots.update(key(name, True) for name in INTEGRATION)
    if (len(expected) != 561 or {k for k in expected if k.endswith(".test")} != roots
            or not HELPERS.keys() <= expected.keys()):
        raise ValueError("review the Cargo test closure")
    return expected


def check_bench(lines):
    # Fingerprints include every emitted byte and assigned ordinal. Timing
    # alone is machine-dependent and is not a correctness criterion.
    results = {}
    for line in lines.splitlines():
        if line.startswith("BENCH "):
            item = json.loads(line[6:])
            name = item.pop("case")
            if name in results or item.pop("ns") <= 0 or set(item) != {"fingerprint", "records", "iterations"}:
                raise ValueError("unexpected ordinal benchmark")
            results[name] = item
    sizes = {"empty": (0, 10000), "single": (1, 10000), "small": (32, 1000), "medium": (16384, 20)}
    shapes = {f"{size}-{kind}-{width}": count for size, count in sizes.items()
              for kind in ["explicit", "mixed", "implicit"] for width in [16, 256]}
    if shapes.keys() != results.keys():
        raise ValueError("incomplete ordinal benchmark")
    for name, result in results.items():
        if ((result["records"], result["iterations"]) != shapes[name]
                or type(result["fingerprint"]) is not int or not 0 <= result["fingerprint"] < 2**64):
            raise ValueError(f"changed ordinal benchmark for {name}")
    return results


def run(binary, name):
    def invoke(flags):
        with tempfile.TemporaryDirectory() as work:
            out = subprocess.run([binary, "--color=never", "--test-threads=1", "--format=pretty", *flags],
                                 cwd=work, capture_output=True, timeout=300, check=False)
        if out.returncode or out.stderr:
            raise ValueError(f"{name} test failure {out.returncode}: {out.stdout!r} {out.stderr!r}")
        return out.stdout.decode()

    before = executable_hash(binary)
    result = invoke([])
    names = [line[5:-7] for line in result.splitlines() if line.startswith("test ") and line.endswith(" ... ok")]
    extra = int(name == "bald_pe_write_exports")
    count = CASES[name]
    if (len(set(names)) != count or len(names) != count
            or f"{count} passed; 0 failed; {extra} ignored; 0 measured; 0 filtered out" not in result):
        raise ValueError(f"review {name} tests: {result}")
    bench = check_bench(invoke(["--ignored", "--show-output"])) if extra else {}
    if before != executable_hash(binary):
        raise ValueError(f"test executable changed for {name}")
    print(json.dumps(dict(test=name, passed=count, bench=len(bench), executable=before)), flush=True)
    return names, bench


def artifacts(path, target, expected):
    seen = set()
    executables = {}
    output = target / TARGET / "release"
    done = False
    for line in path.read_bytes().splitlines():
        item = json.loads(line)
        if done:
            raise ValueError("extra Cargo test output")
        if item["reason"] == "build-finished":
            if item.get("success") is not True:
                raise ValueError("failed Cargo test build")
            done = True
            continue
        if (item["reason"] != "compiler-artifact" or item["target"]["kind"] not in (["lib"], ["test"])
                or not any(Path(p).is_relative_to(output) for p in item["filenames"])):
            continue
        name = item["target"]["name"]
        profile = item["profile"]
        ident = key(name, profile["test"])
        source = item["target"]["src_path"]
        if (item["fresh"] or ident in seen or ident not in expected
                or item["package_id"] != expected[ident]["package_id"]
                or item["target"]["kind"] != expected[ident]["kind"] or item["features"] != expected[ident]["features"]
                or source != expected[ident]["src_path"]
                or tree_hash(Path(source).parent) != expected[ident]["sha256"]
                or profile["opt_level"] != "3" or profile["debug_assertions"] or profile["overflow_checks"]):
            raise ValueError(f"changed test artifact {ident}")
        seen.add(ident)
        if name in CASES and profile["test"]:
            exe = Path(item["executable"])
            if (str(exe) not in item["filenames"] or not exe.is_file() or not exe.stat().st_size
                    or exe.resolve() != exe or not exe.is_relative_to(output)
                    or exe in executables.values()):
                raise ValueError(f"wrong test binary {name}")
            executables[name] = exe
    if not done or seen != expected.keys() or executables.keys() != CASES.keys():
        raise ValueError(f"incomplete Cargo tests {expected.keys() - seen}")
    return executables


def exercise(target, expected, units, views=None):
    target.mkdir()
    env = dict(os.environ, CARGO_TARGET_DIR=str(target), CARGO_INCREMENTAL="0")
    receipts = target / "projections"
    if views:
        receipts.mkdir()
        env.update(RUSTC_WRAPPER=str(Path(byte_program.__file__).resolve()), BALD_BYTE_RUSTC=str(views),
                   BALD_BYTE_TESTS="1", PYTHONDONTWRITEBYTECODE="1")
    messages = target / "artifacts.jsonl"
    with messages.open("xb") as output:
        subprocess.run([*TESTS, "-j1", "--message-format=json-render-diagnostics"], cwd=REPO, env=env,
                       stdout=output, check=True)
    executables = artifacts(messages, target, expected)
    if views:
        needed = {k: units[k.removesuffix(".test")]["projection"]["projected_sha256"] for k in expected
                  if "projection" in units.get(k.removesuffix(".test"), {})}
        actual = {p.name: p.read_text().strip() for p in receipts.iterdir()}
        if actual != needed or units != byte_program.selected(views, LIBRARIES):
            raise ValueError("unexpected test projections")
    return {name: run(executables[name], name) for name in CASES}


def selection(units):
    release = graph(["cargo", "build", "--locked", "--release", "--target", TARGET, "-p", "bald"])
    return validate(units, release, graph(TESTS))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        views = Path(tmp) / "views"
        units = byte_program.stage(views, LIBRARIES)
        expected = selection(units)
        with tempfile.TemporaryDirectory() as work:
            before = exercise(Path(work) / "original", expected, units)
        after = exercise(Path(tmp) / "projected", expected, units, views)
        if before != after or expected != selection(units):
            raise ValueError("different test names, export fingerprints or Cargo inputs")
        print(json.dumps(dict(passed=sum(CASES.values()), fingerprints=24, cargo_test_units=len(expected))))
