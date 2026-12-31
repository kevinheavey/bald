"""Check Bald's original streaming stores and the separate sparse writer."""
import errno
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import application
import cpu
import native_release
import release_client
from verified import ROOT, TARGET, WORKSPACE, package, release_probe, tree_hash

OUTPUT = "bald-output-bytes"
GRAPH = {OUTPUT: ["bytemuck"], "bytemuck": []}
DRIVER = ROOT / "fixtures/reach/streaming.rs"
PROGRAM = "streaming_output"
CHUNK = 64 << 10


def instructions(listing):
    """Recognize the load/store grouping in the one retained Rust function."""
    names = r"(?:cpu_module_)?bald_output_bytes::streaming::copy(?: \(\.llvm\.\d+\))?"
    bodies = re.findall(r"^[0-9a-f]+ <" + names + r">:\n((?:[ \t].+\n)+)", listing, re.M)
    if len(bodies) != 1:
        raise ValueError("expected one isolated streaming function")
    ops = []
    for line in bodies[0].splitlines():
        if not re.search(r"%zmm|\bsfence\b|\bvmovnt", line):
            continue
        raw = line.split(":", 1)[1].strip()
        load = re.fullmatch(r"vmovups\s+(-?0x[0-9a-f]+)?(\([^)]+\)),\s*(%zmm\d+)", raw)
        store = re.fullmatch(r"vmovntdq\s+(%zmm\d+),\s*(?:-?0x[0-9a-f]+)?\([^)]+\)", raw)
        if load:
            ops.append(("load", load[3], int(load[1] or "0", 0), load[2]))
        elif store:
            ops.append(("store", store[1]))
        elif raw == "sfence":
            ops.append(("fence",))
        else:
            raise ValueError(f"review vector operation {line}")
    if [op[0] for op in ops] != ["load"] * 4 + ["store"] * 4 + ["load", "store", "fence"]:
        raise ValueError("review non-temporal transfer order")
    registers = [op[1] for op in ops[:4]]
    offsets = [op[2] for op in ops[:4]]
    if (len(set(registers)) != 4 or registers != [op[1] for op in ops[4:8]]
            or len({op[3] for op in ops[:4]}) != 1 or offsets != [offsets[0] + i * 64 for i in range(4)]
            or ops[8][1] != ops[9][1]):
        raise ValueError("changed cache line grouping or register order")
    return [op[0] for op in ops]


def contents(path):
    expected = (b"\x42" * CHUNK + bytes(2 * CHUNK) + b"\x71" * CHUNK + bytes(CHUNK)
                + b"\x1d" * 13 + bytes(CHUNK))
    if path.read_bytes() != expected:
        raise ValueError("incorrect output data or length")
    # Require real holes in each zero run, even on a file system where
    # writing a buffer of zero bytes would read back identically.
    with path.open("rb") as file:
        tail = 5 * CHUNK + os.sysconf("SC_PAGE_SIZE")
        for start, hole, end in ((0, CHUNK, 3 * CHUNK), (3 * CHUNK, 4 * CHUNK, 5 * CHUNK), (5 * CHUNK, tail, None)):
            if os.lseek(file.fileno(), start, os.SEEK_HOLE) != hole:
                raise ValueError("missing or extended sparse data extent")
            try:
                actual = os.lseek(file.fileno(), hole, os.SEEK_DATA)
            except OSError as error:
                if error.errno != errno.ENXIO or end is not None:
                    raise
                actual = None
            if actual != end:
                raise ValueError("zero range was allocated")
    return dict(sha256=sha256(expected).hexdigest(), length=len(expected), sectors=path.stat().st_blocks)


def check(exe):
    code = subprocess.check_output(["llvm-objdump", "-d", "--demangle", "--no-show-raw-insn", exe], text=True)
    ops = instructions(code)
    runs = []
    for _ in range(2):
        with tempfile.TemporaryDirectory() as path:
            run = subprocess.run([exe], cwd=path, capture_output=True, check=True)
            if run.stdout != b"streamed=768 ordinary=16512\n" or run.stderr:
                raise ValueError(f"wrong streaming client output {run}")
            runs.append(contents(Path(path) / "sparse.bin"))
    if runs[0] != runs[1]:
        raise ValueError("sparse writes differed on repetition")
    return dict(streaming_calls=768, ordinary_calls=16512, repetitions=2, sparse=runs[0], instructions=ops)


NAME = "bald_output_bytes"
HOST = "cpu_module_bald_output_bytes"
FEATURE = 'std::is_x86_feature_detected!("avx512f")'
ADAPTER = """mod streaming;
#[inline]
pub unsafe fn copy(output: &mut [u8], input: &[u8]) {
    unsafe { streaming::copy(output, input) }
}
"""
IMPORT = """#[rust_path = "cpu_module_bald_output_bytes"]
unsafe extern "Rust" {
    pub(super) fn copy(output: &mut [u8], input: &[u8]);
}
"""


def standalone(run):
    """A full, unreduced dependency may fail its own Rattle probe."""
    manifest, read = release_probe(run, OUTPUT)
    plan, probes = read("plan.json"), read("probes.json")
    cargo = read("cargo-units.json")["units"]
    packages = plan["packages"]
    if (plan["action"] != "probe" or plan["roots"] != [OUTPUT] or plan["cargo_flags"] != ["--release"]
            or plan["target"] != TARGET or set(packages) != set(GRAPH) or len(cargo) != 2
            or plan["eligible_count"] != 2 or set(probes) != set(GRAPH)
            or probes[OUTPUT] != {"stage": "passed MIR"}):
        raise ValueError("expected a standalone probe of the output library")
    other = probes["bytemuck"]["stage"]
    if (other not in ("interface", "mir", "passed MIR")
            or (manifest["status"] == "succeeded") != (other == "passed MIR")
            or read("summary.json") != {"external": {other: 1}, "workspace": {"passed MIR": 1}}):
        raise ValueError("inconsistent standalone probe")
    selected = {}
    for key, deps in GRAPH.items():
        name = key.replace("-", "_")
        unit, = (u for u in cargo if u["target"]["name"] == name)
        entry = packages[key]
        path = Path(unit["target"]["src_path"])
        edges = [(d["extern_crate_name"], cargo[d["index"]]["pkg_id"]) for d in unit["dependencies"]]
        if (unit["target"]["kind"] != ["lib"] or unit["platform"] != TARGET or unit["mode"] != "build"
                or unit["pkg_id"] != entry["package_id"] or unit["profile"] != entry["cargo_profile"]
                or unit["features"] != entry["features"] or unit["profile"]["name"] != "release"
                or entry["host_macros"] or entry["build_script"] or not entry["eligible"]
                or entry["dependencies"] != deps or entry["external"] != (key == "bytemuck")
                or edges != [(d, packages[d]["package_id"]) for d in deps]
                or path.name != "lib.rs" or path.is_symlink() or path.parent.is_symlink()):
            raise ValueError(f"unexpected Cargo unit for {name}")
        package(entry["label"], name)
        selected[name] = dict(source=str(path), package_id=unit["pkg_id"],
                              features=unit["features"], original_sha256=tree_hash(path.parent))
    return manifest, read, packages, selected


def mask_import(source, edit):
    """Only the host proc-macro reexport may be absent from the private Rust dependency."""
    match, = re.finditer(
        rb'#\[cfg\(feature = "derive"\)\]\n'
        rb'#\[cfg_attr\(feature = "nightly_docs", doc\(cfg\(feature = "derive"\)\)\)\]\n'
        rb'pub use bytemuck_derive::\{([A-Za-z,\s]+)\};', source)
    names = ["bytemuck_derive::" + n for n in re.findall(r"[A-Za-z]+", match[1].decode())]
    if (edit["rule"] != "host derive import" or edit["file"] != "lib.rs" or edit["fixed_width"] is not True
            or edit["offset"] != source.index(b"pub use bytemuck_derive::{")
            or sorted(names) != edit["imports"]):
        raise ValueError("unexpected proc macro import")
    return source[:match.start()] + re.sub(rb"\S", b" ", match[0]) + source[match.end():]


def dependency(path, info, provider, original):
    src = Path(original["source"]).parent
    features = original["features"]
    full = "derive" in features
    want = ["avx512_simd", "bytemuck_derive", "derive", "extern_crate_alloc"] if full else ["avx512_simd"]
    if (features != want or info["features"] != want or info["package"] != "bytemuck"
            or info["edition"] != "2018" or info["package_id"] != original["package_id"]
            or info["source_sha256"] != original["original_sha256"] or info["source_sha256"] != tree_hash(src)
            or info["host_sha256"] != tree_hash(path) or len(info["edits"]) != int(full)
            or set(provider["host_macros"]) != ({"bytemuck_derive"} if full else set())
            or set(p.relative_to(path) for p in path.rglob("*")) != set(p.relative_to(src) for p in src.rglob("*"))):
        raise ValueError("inconsistent native dependency")
    for file in src.rglob("*"):
        if file.is_file():
            expected = file.read_bytes()
            if full and file == src / "lib.rs":
                expected = mask_import(expected, info["edits"][0])
            if (path / file.relative_to(src)).read_bytes() != expected:
                raise ValueError(f"unexpected edit to {file.name}")
    checks = info["native_only"]["checks"]
    if ([c["test"] for c in checks] != [False, True]
            or not all(re.fullmatch("[0-9a-f]{64}", c[k]) for c in checks for k in ("namespaces_sha256", "mir_sha256"))):
        raise ValueError("invalid dependency checks")


def callers(source, translated, sites, configurations):
    spelling = FEATURE.encode()
    replacement = b'::rt_cpu::detected!("avx512f")'.ljust(len(spelling))
    expected = []
    for name in ("lib.rs", "stream_tests.rs"):
        data = (source / name).read_bytes()
        if data.count(spelling) != 1 or data.replace(spelling, replacement) != (translated / name).read_bytes():
            raise ValueError(f"unreviewed change in {name}")
        expected.append(dict(file=name, byte=data.index(spelling), kind="std AVX-512F detection",
                             source=FEATURE, owners=["std::is_x86_feature_detected"]))
    if sites != expected:
        raise ValueError("unverified caller guard")
    if ([c["test"] for c in configurations] != [False, True]
            or any(not re.fullmatch("[0-9a-f]{64}", c["caller_mir_sha256"]) for c in configurations)):
        raise ValueError("missing verified callers")
    main = ["lib.rs", (source / "lib.rs").read_bytes().index(b"streaming::copy("), "::copy_streaming"]
    test = (source / "stream_tests.rs").read_bytes()
    extra = ["stream_tests.rs", test.index(b"crate::streaming::copy("),
             "::stream_tests::native_streaming_loads_stop_at_a_guard_page_for_every_short_tail#1"]
    if configurations[0]["calls"] != [main] or configurations[1]["calls"] != [main, extra]:
        raise ValueError("unexpected Rust calls")


def build_rules(output, detector, features):
    build = (output / "BUILD.bazel").read_text()
    fields = [(name, json.loads(data)) for name, data in re.findall(
        r"^    (deps|rust_deps|test_deps|crate_features) = (\[[^\n]*\]),$", build, re.M)]
    if (build.count("rust_library(") != 2 or build.count("rattle_library(") != 1
            or re.findall(r'^    name = "([^"]+)",$', build, re.M) != ["cpu_module_dep", HOST, NAME]
            or re.findall(r'^    crate_root = "([^"]+)",$', build, re.M) != ["cpu_dep/lib.rs", "cpu_host/lib.rs"]
            or fields != [("crate_features", features), ("deps", []), ("crate_features", []),
                          ("deps", [":cpu_module_dep"]), ("crate_features", []), ("rust_deps", [":" + HOST]),
                          ("deps", ["//library/std", detector]), ("test_deps", [])]):
        raise ValueError("unexpected Rust or Rattle dependencies")


def validate(manifest, read, entries, selected):
    unit, provider = entries[OUTPUT], entries["bytemuck"]
    output = package(unit["label"], NAME)
    original = Path(selected[NAME]["source"]).parent
    detector, tests, edit = unit["transformations"]
    if (unit["features"] or unit["host_macros"] or tests["rule"] != "locked test metadata"
            or detector["rule"] != "x86-64 target features" or detector["classification"] != "foreign"
            or detector["baseline"] != cpu.BASELINE or detector["fixed_width"] is not True
            or detector != json.loads((output / "cpu-dependency.json").read_bytes())
            or edit["classification"] != "foreign" or edit["rule"] != "native target feature module"
            or edit["file"] != "streaming.rs" or edit["owner"] != "::streaming::copy" or edit["feature"] != "avx512f"
            or edit != json.loads((output / "native-module.json").read_bytes())):
        raise ValueError("unexpected streaming transformations")
    cpu.archive(manifest, read, detector, len(detector["sites"]))
    host = edit["host"]
    retained = output / "cpu_host"
    kernel = (original / "streaming.rs").read_bytes()
    if (host["name"] != HOST or not re.fullmatch("[0-9a-f]{64}", host["body_mir_sha256"])
            or {f.name for f in (output / "src").iterdir()} != {"lib.rs", "stream_tests.rs", "streaming.rt"}
            or {f.name for f in retained.iterdir()} != {"lib.rs", "streaming.rs"}
            or tree_hash(original) != selected[NAME]["original_sha256"] or host["host_sha256"] != tree_hash(retained)
            or (retained / "streaming.rs").read_bytes() != kernel or edit["source_sha256"] != sha256(kernel).hexdigest()
            or (retained / "lib.rs").read_bytes() != ADAPTER.encode()
            or host["adapter_sha256"] != sha256(ADAPTER.encode()).hexdigest()
            or (output / "src/streaming.rt").read_bytes() != IMPORT.encode()
            or edit["import_sha256"] != sha256(IMPORT.encode()).hexdigest()):
        raise ValueError("changed Rust kernel or import")
    callers(original, output / "src", detector["sites"], edit["configurations"])
    dependency(output / "cpu_dep", host["dependency"], provider, selected["bytemuck"])
    build_rules(output, detector["library"], selected["bytemuck"]["features"])
    return edit["source_sha256"]


def check_macros(read, entry, artifacts):
    """The release union enables a host derive dependency even though the kernel uses no macros."""
    units = read("cargo-units.json")["units"]
    provider, = (u for u in units if u["pkg_id"] == entry["package_id"] and u["platform"] == TARGET)
    tools = {}
    for edge in provider["dependencies"]:
        tool = units[edge["index"]]
        if tool["platform"] is not None or tool["target"]["kind"] != ["proc-macro"]:
            raise ValueError("unexpected dependency of bytemuck")
        key = tool["target"]["name"]
        if key in tools or key != edge["extern_crate_name"]:
            raise ValueError("ambiguous macro dependency")
        tools[key] = (tool["pkg_id"], tool["features"], tool["target"]["src_path"])
    built = {}
    for file, item in artifacts.items():
        if file.suffix != ".so":
            continue
        key = item["target"]["name"]
        if key in built or item["target"]["kind"] != ["proc-macro"]:
            raise ValueError("unexpected host artifact")
        built[key] = (item["package_id"], item["features"], item["target"]["src_path"])
    if (built != tools or tools.keys() != entry["host_macros"].keys()
            or any(tools[k][:2] != (v["package_id"], v["features"]) for k, v in entry["host_macros"].items())):
        raise ValueError("different release derive inputs")


def rust_objects(folder, features):
    """All three Rust libraries at the Rust ABI boundary must use one toolchain."""
    shim = NAME + "_shims_crate"
    versions = set()
    objects = {}
    for crate, upstream in [("bytemuck", None), (HOST, "bytemuck"), (shim, HOST)]:
        archive, = folder.glob(f"lib{crate}-*.rlib")
        dump = subprocess.run(["llvm-readelf", "-p", ".comment", archive], check=True,
                              capture_output=True, text=True)
        stamps = set(re.findall(r"\] rustc version (.+)$", dump.stdout, re.M))
        if len(stamps) != 1:
            raise ValueError(f"missing or ambiguous Rust compiler identity for {crate}")
        versions.update(stamps)
        params = Path(str(archive) + "-0.params").read_text().splitlines()
        deps = [line.removeprefix("--extern=") for line in params if line.startswith("--extern=")]
        flags = dict(m.groups() for line in params
                     if (m := re.fullmatch(r"(?:-C|--codegen=)([^=]+)=(.+)", line)))
        enabled = sorted(line for line in params if line.startswith("feature="))
        if (f"--target={TARGET}" not in params or f"--crate-name={crate}" not in params
                or flags.get("opt-level") != "3"
                or any(k in flags for k in ("target-cpu", "target-feature"))
                or (crate != shim and (flags.get("debug-assertions"), flags.get("overflow-checks")) != ("no", "no"))
                or enabled != (sorted(f'feature="{v}"' for v in features) if crate == "bytemuck" else [])
                or [d.split("=", 1)[0] for d in deps] != ([upstream] if upstream else [])
                or (upstream and Path(deps[0].split("=", 1)[1]).name != objects[upstream])):
            raise ValueError(f"changed Bazel Rust inputs for {crate}")
        objects[crate] = archive.name
    version, = versions
    return version


def main(run):
    command = json.loads((run / "invocation.json").read_bytes())["args"][0]
    inputs = standalone(run) if command == "probe" else application.survey(run, GRAPH)
    manifest, read, entries, selected = inputs
    kernel = validate(*inputs)
    client = DRIVER.read_bytes()
    label = entries[OUTPUT]["label"]
    with tempfile.TemporaryDirectory() as tmp:
        exe, artifacts = native_release.exact_reference(Path(tmp), PROGRAM, client, selected)
        check_macros(read, entries["bytemuck"], artifacts)
        rust = check(exe)
    rattle = release_client.translated(label, client, PROGRAM, check)
    host = rust_objects(WORKSPACE / "bazel-bin" / label[2:], selected["bytemuck"]["features"])
    reference = subprocess.check_output(["rustc", "-Vv"], text=True).strip()
    if manifest["tools"]["rustc"] != reference:
        raise ValueError("different Rust reference toolchain")
    if rust != rattle or kernel != validate(*inputs) or client != DRIVER.read_bytes():
        raise ValueError("streaming comparison or provenance changed")
    print(json.dumps(dict(source=command, invocation=manifest["id"], mixed=True, proved=False,
                          cargo_rustc=reference.splitlines()[0], bazel_rustc=host,
                          bytemuck=read("probes.json")["bytemuck"]["stage"], label=label,
                          client_sha256=sha256(client).hexdigest(), kernel_sha256=kernel, **rust)))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))

