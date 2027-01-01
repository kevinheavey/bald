"""Bind the focused section client to the captured application and translated dependencies."""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

import application
import bridge
import compression
import elf32_source
import memchr_release
import native_compression
import native_release
import ruzstd_release
import section_source
import zlib_release
from measure import digest
from research import bazel, failures
from verified import ROOT, TARGET, WORKSPACE, generation, package, report, single_release, tree_hash

CASE = Path(__file__).with_name("shards")
REPO = ROOT.parents[2]
ROOTS = ["bald-input-decompress", "bald-input-elf32", "bald-debug-compress"]
# The full linker enables additional features in these five indirect units.
# Supply that same union to the private reference build and verify *every*
# target artifact, including dependencies outside the focused source.
EXTRA = ["bytemuck", "twox-hash", "linux-raw-sys", "nix", "rustix", "bald-par", "rayon"]
CRATES = [
    "bald_input_decompress", "bald_input_elf32", "bald_input_storage", "bald_error", "bald_debug_compress",
    "adler2", "rustc_hash", "bald_error_core", "bald_elf_arm_pc", "bald_elf_i386",
    "bald_elf_sh4", "bald_elf_loongarch", "bytemuck",
    "bald_elf_abi", "bald_elf_types", "bald_binary_read", "bald_par", "rayon",
    "memchr", "zlib_rs", "zstd_safe", "ruzstd", "libdeflater", "miniz_oxide", "anyhow",
]
FILES = {
    "input-decompress": "791b46eb893a2fe6b6b0bdeec0bb3b8f4406ce570c4405c619e822ab127a00a8",
    "input-elf32": "a1fdc8dca7954069bd3d55dce068b4ce7737c887d94f760d49c6fc9c21d62000",
    "elf-types": "e9450940b5cb1ecafc65d2ac5aef37e2f2df449317f11498ca13716a7b8894cc",
    "elf-abi": "c7a42f5e7dc92c8ad1bf4aacd0664668189d015832a067a041ee8a5442eb1590",
    "binary-read": "424fb4137cf0dbd68fd504eced4a8e1bd85ece969fce0d72231cd85d7f30ccb9",
    "debug-compress": "14ade6fa14924f2c3eca2a75d9445d1fd930a1cf2538492fc303eb1f51448090",
}
STORED = "d32ef0c3593863f73729e0b2de6b99813f12816290ece4dd66698f714903bb3a"
ENDIAN = "8c67b8b09063049fbce3d6afc0bbec94b194da35fae01b2447ca974432b481f8"


def selected(run):
    """Reconstruct the three closures by walking Cargo's actual target edges."""
    captured = report(run, "reach")
    if (captured["flags"] != ["--release", "--bin", "bald"]
            or json.loads((run / "invocation.json").read_bytes())["args"] != ["reach", "bald", "zlib_rs", "--release"]):
        raise ValueError("need the successful zlib_rs application reach run")
    return required_libraries(captured)


def required_libraries(captured):
    expected = captured["expected_units"]
    command = ["cargo", "build", "--offline", "--locked", "--target", TARGET, "-p", "bald",
               *captured["flags"], "-Z", "unstable-options", "--unit-graph"]
    cargo = json.loads(subprocess.check_output(command, cwd=REPO, env=dict(os.environ, RUSTC_BOOTSTRAP="1")))
    units = application.target_units(cargo, expected)
    pending = [root.replace("-", "_") for root in ROOTS]
    required = {}
    while pending:
        name = pending.pop()
        if name in required:
            continue
        unit = units[name]
        required[name] = expected[name]
        for edge in unit["dependencies"]:
            dep = cargo["units"][edge["index"]]
            if dep["platform"] == TARGET and dep["target"]["kind"] == ["lib"]:
                pending.append(dep["target"]["name"])
    if (required["bald_input_decompress"]["features"] != ["native-zlib", "native-zstd"]
            or required["bald_debug_compress"]["features"] != ["native-zstd"]
            or any(tree_hash(Path(r["source"]).parent) != r["original_sha256"] for r in required.values())):
        raise ValueError("release libraries or native codec features changed")
    print("selected", len(required), "target libraries out of", len(units), flush=True)
    return required


def oracle(root, required, extra_crates=()):
    root.mkdir()
    names = ROOTS + EXTRA
    encode = native_release.private_reference(
        root, "encode", (CASE / "encode.rs").read_bytes(), required, names,
        features={n: required[n.replace("-", "_")]["features"] for n in names})
    # Collect the target rlibs of the same, now cached build, including
    # transitive dependencies not exported by a workspace manifest.
    cmd = ["cargo", "build", "--offline", "--manifest-path", root / "Cargo.toml", "--locked",
           "--release", "--target", TARGET, "--target-dir", root / "target", "--bin", "encode",
           "-j2", "--message-format=json-render-diagnostics"]
    args, _, objects = native_release.cargo_artifacts(cmd, [*CRATES, *extra_crates], required)
    return encode, args, objects


def dependencies(reports, required):
    codec, miniz, memchr, deflate, zstd, ruzstd, records, table = reports
    mz, expected, _ = compression.inputs(miniz)
    marker, cpu, marker_unit, _, _ = memchr_release.inputs(memchr)
    frames, _, _, frame_units, detector, _, _ = ruzstd_release.inputs(ruzstd)
    labels = dict(zlib_rs=zlib_release.inputs(codec)[0], miniz_oxide=mz["miniz_oxide"], adler2=mz["adler2"],
                  memchr=marker, ruzstd=frames)
    for name, unit in (expected | frame_units | zlib_release.EXPECTED | {"memchr": marker_unit}).items():
        if {k: required[name][k] for k in unit} != unit:
            raise ValueError(("library differs from application", name))
    entry, original, expected_hash, _ = single_release(table, "rustc-hash@2.1.3", "rustc_hash", ["default", "std"])
    if (entry["transformations"] or tree_hash(package(entry["label"], "rustc_hash") / "src") != tree_hash(original)
            or {k: required["rustc_hash"][k] for k in expected_hash} != expected_hash):
        raise ValueError("review the section override map")
    labels["rustc_hash"] = entry["label"]
    if cpu != detector:
        raise ValueError("different CPU providers")
    for path, key in ((deflate, "libdeflater"), (zstd, "zstd_safe")):
        _, _, _, native = native_compression.inputs(path, key)
        entries = json.loads((path / "plan.json").read_bytes())["packages"]
        for name, source in native["sources"].items():
            unit = required[name]
            if (source != unit["original_sha256"] or unit["package_id"] != entries[name]["package_id"]
                    or unit["features"] != entries[name]["features"]):
                raise ValueError(("native source or feature mismatch", name))
        labels[key] = native["labels"][key]
    entry = generation(records, ["bald-binary-read"])["bald-binary-read"]
    endian = package(entry["label"], "bald_binary_read") / "src/endian.rs"
    if (digest(endian) != ENDIAN or entry["features"] or entry["package_id"] != required["bald_binary_read"]["package_id"]
            or [t["rule"] for t in entry["transformations"]] != ["boolean trait constants"]):
        raise ValueError("review the generated endian helpers")
    return labels, endian


def section(text, first, last):
    if text.count(first) != 1:
        raise ValueError(("ambiguous source", first))
    begin = text.index(first)
    return text[begin:text.index(last, begin + len(first))]


def extracts():
    """Extract complete functions, retaining the two release-native features."""
    files = {}
    for name, expected in FILES.items():
        b = (REPO / "crates" / ("bald-" + name) / "src/lib.rs").read_bytes()
        if sha256(b).hexdigest() != expected:
            raise ValueError(("review extraction", name))
        files[name] = b.decode()

    def load(file):
        return (CASE / file).read_text()

    raw = files["input-decompress"]
    body = (section(raw, "/// Logical size", "#[cfg(all(test, feature")
            + section(raw, "fn check_zlib_size(", "#[cfg(test)]"))
    elf = files["input-elf32"]
    elf32 = (section(elf, "fn u32_at<", "/// Convert whole")
             + "pub " + section(elf, "fn inflate<", "/// Widen a 32-bit"))
    stored = (REPO / "crates/bald-debug-compress/src/stored.rs").read_bytes()
    if sha256(stored).hexdigest() != STORED:
        raise ValueError("review the level-zero block writer")
    encoder = "\n".join([
        "mod output { use crate::bald_par;",
        "mod stored {", stored.decode().split("#[cfg(test)]")[0], "}",
        section(files["debug-compress"], "use miniz_oxide::deflate::core::{", "#[cfg(test)]"), "}",
    ])
    driver = load("view.rs") + "\n" + load("drive.rs")
    # In the control, the ELF32 helper calls the real Cargo library.
    original = "\n".join([load("original.rs"), "mod elf32 { use super::{Context, Result};",
                           elf32, "}", body, encoder, driver])
    return original, files, body, elf32, encoder, driver


def sources(endian):
    original, files, body, elf32, encoder, driver = extracts()

    def load(file):
        return (CASE / file).read_text()

    # .rt accepts only cfg(test). Evaluate each positive feature guard
    # after checking the captured feature set. Retain every guarded body.
    for feature, count in (("native-zlib", 3), ("native-zstd", 4)):
        cfg = f'#[cfg(feature = "{feature}")]'
        if body.count(cfg) != count:
            raise ValueError(("unexpected codec gate count", feature))
        body = body.replace(cfg, " " * len(cfg))
    native = '#[cfg(feature = "native-zstd")]'
    if encoder.count(native) != 1 or encoder.count("use rayon::prelude::*;") != 1:
        raise ValueError("unexpected encoder feature or iterator imports")
    # The focused Par exposes inherent methods for these two map shapes.
    encoder = encoder.replace(native, " " * len(native)).replace("use rayon::prelude::*;", "")
    call = "zstd_safe::decompress(&mut *bytes, frame)"
    if body.count(call) != 1 or body.count('cfg!(feature = "native-zstd")') != 1:
        raise ValueError("review the slice instantiation or native feature query")
    body = body.replace('cfg!(feature = "native-zstd")', "true")
    # This projection uses record fields as values. No packed addresses
    # cross the ABI. Use the original range and FixedRecord implementations
    # plus the verified boolean-specialization output for the endian module.
    read = files["binary-read"]
    records = "\n".join([
        "mod bald_binary_read {",
        section(read, "/// Return the exclusive end of a byte range", "/// Read an unaligned fixed"),
        section(read, "/// A borrowed fixed-width", "/// A checked, zero-copy table"),
        section(read, "macro_rules! endian_readers", "/// A checked cursor"),
        "pub mod endian {", concrete_integers(endian.read_text().split("#[cfg(test)]")[0]), "} }",
        "use bald_binary_read::endian::{ByteOrder, Le};",
    ])
    fields = section(files["elf-abi"], "pub struct Shdr {", "#[inline]")
    constants = [line for line in files["elf-types"].splitlines()
                 if line.startswith(("pub const ELFCOMPRESS_", "pub const SHT_NOBITS:", "pub const SHF_COMPRESSED:"))]
    focused = "\n".join([
        section_source.adapter(load("main.rt"), REPO), load("diagnostic.rs"),
        section_source.parser(REPO, files["elf-types"]), *constants, fields, records,
        "mod elf32 { use super::{bald_binary_read, Context, Result}; use crate as bald_input_decompress;",
        elf32, "}", body, encoder, driver,
    ])
    return original, focused


def concrete_integers(source):
    """Scope a proof workaround to the six sealed integer implementations.

    A higher-ranked TryFrom<&'a [u8]> through an associated array type
    gives a generated proof with incompatible lifetimes. Keep the bound
    and let the macro perform the same conversion at each concrete type.
    Rust and Rattle both run this form in the adapter comparison.
    """
    edits = [
        ("    const SIZE: usize;",
         "    const SIZE: usize;\n    fn bytes_from(b: &[u8]) -> Option<Self::Bytes>;"),
        ("            const SIZE: usize = size_of::<$ty>();",
         "            const SIZE: usize = size_of::<$ty>();\n"
         "            #[inline(always)]\n"
         "            fn bytes_from(b: &[u8]) -> Option<Self::Bytes> { b.try_into().ok() }"),
        ("data.get(at..at.checked_add(T::SIZE)?)?.try_into().ok()?",
         "T::bytes_from(data.get(at..at.checked_add(T::SIZE)?)?)?"),
    ]
    for interval in ("..T::SIZE", "at..at + T::SIZE"):
        edits.append((f"let Ok(raw) = b[{interval}].try_into()",
                      f"let Some(raw) = T::bytes_from(&b[{interval}])"))
    if (source.count("int!(u16, u32, u64, i16, i32, i64);") != 1
            or source.count("impl Int for ") != 1 or "bytes_from" in source):
        raise ValueError("review the sealed integer list")
    for old, new in edits:
        if source.count(old) != 1:
            raise ValueError(("review endian integer conversion", old))
        source = source.replace(old, new)
    return source


def controls(work, root, args, objects, original, focused):
    before = {p: digest(p) for p in objects}
    flags = ['--cfg=feature="native-zlib"', '--cfg=feature="native-zstd"', "--cap-lints=allow"]
    programs = {}
    for name, src, extra in [
        ("cargo", original, []),
        ("rust_abi", (CASE / "bridge.rs").read_text() + "\n" + focused,
         ["-L", f"native={root}", "-C", f"link-arg=-Wl,-rpath,{root}"]),
    ]:
        path = work / name
        subprocess.run([*args, *flags, *extra, "-", "-o", path], input=src.encode(), check=True)
        programs[name] = path
    if before != {p: digest(p) for p in objects}:
        raise ValueError("changed reference libraries")
    return programs


def final_accessors(source):
    # Only this projected, closed module. Both generated implementations
    # define constants and inherit all default bodies. The final keyword
    # makes that fact explicit for the prover, without changing a call.
    for flag in ("false", "true"):
        impl = section(source, f"impl ByteOrder for Order<{flag}> {{", "\n}")
        if "fn " in impl or impl.count("const ") != 2:
            raise ValueError("unexpected byte-order override")
    if source.count("impl ByteOrder for ") != 2:
        raise ValueError("unreviewed byte order implementation")
    for method in ("get", "put", "get_at", "put_at", "read"):
        key = f"\n    fn {method}<T: Int>("
        if source.count(key) != 1:
            raise ValueError("review byte order generic method")
        source = source.replace(key, key.replace("fn ", "final fn "))
    return source


def client(root, required, labels, focused):
    scheduler = native_release.build(["bald-par"], ["bald_par", "rayon"])
    for name, item in scheduler[1].items():
        unit = required[name]
        if (unit["features"] != item["features"] or unit["package_id"] != item["package_id"]
                or unit["original_sha256"] != tree_hash(Path(item["target"]["src_path"]).parent)):
            raise ValueError("unexpected scheduler input")
    header = bridge.prepare(CASE, root, scheduler)
    native = json.loads((root / "native.json").read_bytes())
    if not native["native"]["callbacks"]:
        raise ValueError("missing native worker callback")
    spec = root / "BUILD.bazel"
    rules = spec.read_text()
    marker = '    deps = ["//library/std"],'
    if rules.count(marker) != 2 or rules.count('"rattle_binary"') != 1:
        raise ValueError("review client dependencies")
    rules = rules.replace('"rattle_binary"', '"rattle_binary", "rattle_library"')
    deps = json.dumps(["//library/std", *labels.values()])
    spec.write_text(rules.replace(marker, f"    deps = {deps},"))
    (root / "src").mkdir()
    source = native_compression.slice_calls(final_accessors(focused),
                                            native_compression.byte_sinks(package(labels["zstd_safe"], "zstd_safe")))
    if "bald_elf_abi" in labels:
        source = elf32_source.packed(source, REPO)
    (root / "src/main.rt").write_text(header + source)
    # Give the local record and endian projection its own ordinary
    # theorem build, independent of the callback and foreign codecs.
    records = section(source, "mod bald_binary_read {", "use bald_binary_read::endian::{ByteOrder")
    reader = root / "reader"
    (reader / "src").mkdir(parents=True)
    (reader / "src/lib.rt").write_text("#![dialect(Rust)]\n" + records)
    (reader / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_library")\n'
        'rattle_library(name="reader", crate_edition="2024", const_eval=True, '
        'debug_assertions=False, deps=["//library/std"])\n')
    stamp = tree_hash(root)
    bazel(f"//{root.name}/reader")
    meta = WORKSPACE / "bazel-bin" / root.name / "reader"
    if not all((meta / ("reader." + s)).is_file() for s in ("theorem", "tests.theorem", "typing")):
        raise ValueError("missing record reader theorem")
    print("record reader library checked", tree_hash(reader), flush=True)
    # Attempt the library theorem with the very same source, dependencies
    # and native bridge. Add no contracts or foreign axioms. A foreign
    # executable requires assumptions even to configure a verdict target.
    check = bazel(f"//{root.name}:shards_checked", check=False)
    if not check.returncode:
        raise ValueError("review the new theorem before linking the scheduler")
    actions = failures(check.stderr)
    diagnostic = {label: item["errors"] for label, item in actions.items()}
    # Only a failed client theorem and the known library obligations
    # count. Test-only name resolution errors and build failures do not.
    expected = {labels[name] + ":" + name: total for name, total in
                [("libdeflater", 15), ("zstd_safe", 57), ("zlib_rs", 14), ("ruzstd", 16)]}
    focus = f"//{root.name}:shards_checked"
    if (any(diagnostic.get(key) != count for key, count in expected.items())
            or diagnostic.get(focus) != 13 or actions[focus]["unresolved_names"]):
        raise ValueError(("review theorem failures", diagnostic))
    start = check.stderr.index("Checking the theorem of " + focus + " failed:")
    messages = check.stderr[start:].split("found 13 errors", 1)[0]
    direct = Counter(line for line in messages.splitlines() if line.startswith("error:"))
    if direct != Counter({
        "error: no proof can be generated yet for a cast from a number to a pointer, or of a function pointer": 8,
        "error: no proof can be generated yet for a pointer to a function that needs `T` or its bounds to last; "
        "add a bound like `T: 'static`": 5,
    }):
        raise ValueError(("review callback diagnostics", direct))
    print("theorems refused", json.dumps(diagnostic, sort_keys=True), flush=True)
    print("client failures", json.dumps(direct, sort_keys=True), flush=True)
    program = WORKSPACE / "bazel-bin" / root.name / "shards"
    result = bazel(f"//{root.name}:shards", check=False)
    if result.returncode:
        raise RuntimeError(result.stderr)
    if (tree_hash(root) != stamp or digest(program.parent / "checked/libhost.so") != native["binary"]
            or not program.with_suffix(".unproved").is_file() or program.with_suffix(".verdict").exists()):
        raise ValueError("wrong native binary, proof mode or client")
    print("unproved callback client", stamp, "executable", digest(program), flush=True)
    return program
