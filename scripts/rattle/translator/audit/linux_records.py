"""Compare the selected Linux C records and field operations on x86-64."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from dispatch import instructions
from measure import digest
from native_release import compiler
from research import bazel, binary
from verified import ROOT, TARGET, WORKSPACE, package, single_release, tree_hash

REQUEST = "linux-raw-sys@0.12.1"
NAME = "linux_raw_sys"
FEATURES = "auxvec default elf errno general ioctl no_std prctl std".split()
SOURCE = ROOT / "fixtures/linux_records.rs"
OUTPUT = b"65536 records 18026251428751736832\n"


def assertions(edit, original, generated):
    """Compare each recorded type and check against the locked x86-64 inputs."""
    fields = "char schar uchar short ushort int uint long ulong longlong ulonglong float double".split()
    types = "i8 i8 u8 i16 u16 i32 u32 i64 u64 i64 u64 f32 f64".split()
    before = (original / "lib.rs").read_bytes()
    after = (generated / "src/lib.rs").read_text()
    if (edit["rule"] != "compile-time primitive checks" or edit["file"] != "lib.rs"
            or edit["before"] != sha256(before).hexdigest() or "static_assertions::" in after):
        raise ValueError("missing test-only primitive assertions")
    for field, ty, site in zip(fields, types, edit["sites"], strict=True):
        size = field == "char"
        left, right = f"ctypes::c_{field}", f"libc::c_{field}"
        name = "assert_eq_size" if size else "assert_type_eq_all"
        call = f"static_assertions::{name}!({left}, {right});"
        translated = (f"size_of::<{left}>() == ::core::mem::size_of::<::core::primitive::{ty}>()"
                      if size else f"{name}::<{left}, ::core::primitive::{ty}>();")
        if (site["types"] != [left, right] or site["resolved"] != [ty, ty]
                or site["operation"] != ("size equality" if size else "type equality")
                or before[site["start"]:site["end"]] != call.encode() or after.count(translated) != 1):
            raise ValueError(f"missing or changed check for {left}")


def isolated_assertions(folder, generated):
    # The full test target also needs every proof in the normal library.
    # Compile the unedited prefix containing all type definitions and all
    # thirteen tests, with exactly the same feature set and dependencies.
    src = (generated / "src/lib.rs").read_text()
    matched, = re.finditer(r"^#\[cfg\(test\)\]\nmod assertions \{\n.*?^\}\n", src, re.M | re.S)
    prefix = src[:matched.end()]
    if prefix.count("const _:") != 13 or "pub use std::os::raw as ctypes;" not in prefix:
        raise ValueError("unexpected primitive assertion module")
    crate = folder / "primitive"
    (crate / "src").mkdir(parents=True)
    (crate / "src/lib.rs").write_text(prefix)
    (crate / "BUILD.bazel").write_bytes((generated / "BUILD.bazel").read_bytes())
    stamp = tree_hash(crate)
    result = bazel(f"//{folder.name}/primitive:{NAME}", check=False)
    theorem = WORKSPACE / "bazel-bin" / folder.name / "primitive" / f"{NAME}.tests.theorem"
    if result.returncode or tree_hash(crate) != stamp or not theorem.is_file() or not theorem.stat().st_size:
        raise ValueError(f"isolated test assertions failed\n{result.stderr[-2000:]}")
    print("13 primitive assertions passed in isolation", stamp, flush=True)


def inputs(probe, comparison):
    entry, original, expected, _ = single_release(probe, REQUEST, NAME, FEATURES)
    generated = package(entry["label"], NAME)
    tests, debug, layouts, metadata = entry["transformations"]
    assertions(tests, original, generated)
    records = json.loads((generated / "packed.json").read_bytes())
    unions = sorted(k for k, v in records.items() if v["representation"] == "union")
    packed = sorted((v["representation"]["packed"], v["size"]) for k, v in records.items() if k not in unions)
    if (entry["edition"] != "2021" or len(unions) != 10 or packed != [(1, 12), (1, 32), (4, 84)]
            or debug["rule"] != "Debug for optional C function pointers"
            or sum(len(s["fields"]) for s in debug["records"]) != 5
            or sorted(layouts["unions"]) != unions or sorted(layouts["records"]) != sorted(records)
            or metadata["rule"] != "locked test metadata"
            or metadata["test_graph"]["dev_names"] != ["libc", "static_assertions"]):
        raise ValueError("unexpected record or test inventory")

    manifest = json.loads((comparison / "invocation.json").read_bytes())
    report = comparison / "comparison.json"
    if (manifest["id"] != comparison.name or manifest["status"] not in {"failed", "succeeded"}
            or manifest["sha256"][report.name] != digest(report)
            or manifest["args"] not in [["compare", REQUEST, str(s), "--release"]
                                        for s in (SOURCE, SOURCE.relative_to(ROOT))]):
        raise ValueError("expected a completed Linux record comparison")
    info = json.loads(report.read_bytes())
    label = info["client_label"]
    client = package(label, "driver_compare") / "src/main.rs"
    site, = info["packed"]["sites"]
    if (set(info["units"]) != {NAME} or info["library"] != entry["label"] or info["target"] != TARGET
            or info["profile"]["name"] != "release" or info["driver_sha256"] != digest(SOURCE)
            or any(info[k] != v or info["units"][NAME][k] != v for k, v in expected.items())
            or info["staged_sha256"] != tree_hash(generated / "src")
            or info["commands"][-1]["argv"][-1] != label or site["file"] != "main.rs"
            or site["before"] != digest(SOURCE) or site["after"] != digest(client)
            or info["packed"]["sha256"] != digest(client) or site["accesses"] != 24):
        raise ValueError("stale or incomplete client translation")
    return original, generated, expected, entry["label"], client.read_bytes()


def dimensions(original):
    # This is a test oracle for a fixed registry release. The original Rust
    # library supplies the values, independently of the translator registry.
    # Use the last declaration of each name (64-bit ELF follows 32-bit ELF).
    items = []
    for module, file, counts in [("elf", "elf.rs", (10, 46)), ("general", "x86_64/general.rs", (124, 533))]:
        source = (original / file).read_text()
        matches = re.findall(r"^pub (struct|union) (\w+)\s*\{([^{}]+)\}", source, re.M)
        shapes = {n: (k, re.findall(r"\bpub (\w+):", b)) for k, n, b in matches}
        selected = set(re.findall(r"^pub (?:struct|union) (\w+)", source, re.M))
        if module == "general":
            selected -= {"__BindgenBitfieldUnit", "__IncompleteArrayField"}
        offsets = sum(len(fields) for kind, fields in shapes.values() if kind == "struct")
        if set(shapes) != selected or (len(shapes), offsets) != counts:
            raise ValueError(f"incomplete {module} record inventory")
        for name, (kind, fields) in sorted(shapes.items()):
            ty = f"{NAME}::{module}::{name}"
            items.extend([f"core::mem::size_of::<{ty}>()", f"core::mem::align_of::<{ty}>()"])
            if kind == "struct":
                items.extend(f"core::mem::offset_of!({ty}, {field})" for field in fields)
    return items


def append_layout(source, items):
    if source.count(b"fn main() {") != 1 or b"layout_values" in source:
        raise ValueError("unrecognized record driver")
    body = ["\nfn layout_values() {"]
    for start in range(0, len(items), 48):
        chunk = items[start:start + 48]
        body.extend([f"    const VALUES_{start}: [usize; {len(chunk)}] = [",
                     *[f"        {expr}," for expr in chunk],
                     "    ];", f'    for n in VALUES_{start} {{ println!("{{}}", n); }}'])
    body.append("}\n")
    return source.replace(b"fn main() {", b"fn main() { layout_values();") + "\n".join(body).encode()


def inspect(program, language):
    symbols = subprocess.check_output(["nm", "-C", "--defined-only", program], text=True)
    for name, offset in {"event_data": 4, "store_event": 4, "dynamic_value": 8,
                         "block_count": 8, "remap_length": 24, "child_status": 24}.items():
        symbol, = re.findall(rf"^[0-9a-f]+ [Tt] ((?:\w+::)?{name})$", symbols, re.M)
        ops = [" ".join(s.split()) for s in instructions(program, symbol)]
        address = f"QWORD PTR [rdi+0x{offset:x}]"
        valid = [[f"mov rax,{address}", "ret"], [f"mov rdi,{address}", "mov rax,rdi", "ret"]]
        if name == "store_event":
            valid = [[f"mov {address},rsi", "ret"]]
        if name == "child_status":
            # Reading an enclosing struct could inspect uninitialized
            # bytes. Require exactly one 32-bit load of the status.
            address = f"DWORD PTR [rdi+0x{offset:x}]"
            valid = [[f"mov eax,{address}", "ret"], [f"movsxd rax,{address}", "ret"],
                     [f"movsxd rdi,{address}", "mov rax,rdi", "ret"]]
        print(language, name, ops, flush=True)
        if ops not in valid:
            raise ValueError(f"unexpected code for {name}")


def run(program, items):
    control = None
    for _ in range(2):
        result = subprocess.run([program], check=True, capture_output=True, timeout=60)
        if result.stderr or not result.stdout.endswith(OUTPUT):
            raise ValueError(f"unexpected output for {program}")
        data = result.stdout.removesuffix(OUTPUT)
        if len(data.splitlines()) != len(items) or not re.fullmatch(rb"(?:[0-9]+\n)+", data):
            raise ValueError("missing layout values")
        if control is not None and data != control:
            raise ValueError("unstable layout values")
        control = data
    return control


def compare(control, actual, items):
    for expr, expected, value in zip(items, control.splitlines(), actual.splitlines(), strict=True):
        if value != expected:
            raise ValueError(f"{expr} returned {value!r}, expected {expected!r}")


def audit(probe, comparison):
    initial = inputs(probe, comparison)
    original, generated, expected, label, client = initial
    items = dimensions(original)
    rustc = compiler([REQUEST], [NAME], expected={NAME: expected})
    with (tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="linux_records_") as folder,
          tempfile.TemporaryDirectory() as tmp):
        base = Path(tmp)
        original_driver = base / "input.rs"
        staged_driver = base / "edited.rs"
        original_driver.write_bytes(append_layout(SOURCE.read_bytes(), items))
        staged_driver.write_bytes(append_layout(client, items))
        native = base / "native"
        obj = base / "access.o"
        subprocess.run([*rustc, original_driver, "-o", native], check=True)
        subprocess.run([*rustc, "--emit=obj", "--crate-type=lib", "-Adead_code",
                        SOURCE, "-o", obj], check=True)
        oracle = run(native, items)
        inspect(obj, "Rust")

        # Compile the rewritten graph with rustc as a separate control.
        lib = base / f"lib{NAME}.rlib"
        cfg = [v for feat in FEATURES for v in ["--cfg", f'feature="{feat}"']]
        subprocess.run([rustc[0], "--target", TARGET, "-O", "--edition=2021", "--crate-name", NAME,
                        "--crate-type=rlib", *cfg, generated / "src/lib.rs", "-o", lib], check=True)
        staged = base / "staged"
        subprocess.run([rustc[0], "--target", TARGET, "-O", "--edition=2024",
                        "--extern", f"{NAME}={lib}", staged_driver, "-o", staged], check=True)
        compare(oracle, run(staged, items), items)

        isolated_assertions(Path(folder), generated)
        exe, proved = binary(Path(folder), "check_records", staged_driver.read_bytes(), [label])
        compare(oracle, run(exe, items), items)
        inspect(exe, "Rattle")
        if inputs(probe, comparison) != initial:
            raise ValueError("inputs changed during audit")
        print("layout SHA-256", sha256(oracle).hexdigest())
        print(len(items), "layout values, 65536 records, 5 partial signals and callback addresses matched twice, verdict", proved)


if __name__ == "__main__":
    audit(*(Path(arg).resolve(strict=True) for arg in sys.argv[1:]))
