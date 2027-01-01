"""Match release compression, bounded decoding and Bald's raw block decisions."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from deflate_cases import cases, validate
from native_release import compiler
import zlib_release
from verified import ROOT, TARGET, WORKSPACE, package, tree_hash

CLIENT = Path(__file__).with_suffix(".rs")
DECODE = ROOT.parents[2] / "crates/bald-input-decompress/src/lib.rs"
FEATURES = {"adler2": ["default", "std"], "miniz_oxide": ["block-boundary", "default", "with-alloc"]}


def client():
    # Include the whole piece decoder, including the lazy checksum.
    start = b"fn deflate_piece("
    checksum = b"    (written == out.len()).then(|| zlib_rs::adler32::adler32(1, out))\n}"
    source = DECODE.read_bytes()
    if source.count(start) != 1 or source.count(checksum) != 1:
        raise ValueError("recheck Bald's block decoder")
    piece = source[source.index(start):source.index(checksum) + len(checksum)]
    if sha256(piece).hexdigest() != "833a3835676e9edab8ec7589feb7ac2e6576bf1044e457b66b477de0a708962a":
        raise ValueError("review changes to deflate_piece")
    return CLIENT.read_bytes() + b"\n" + piece + b"\n"


def same_sources(original, generated, adjust):
    def files(root):
        return {f.relative_to(root) for f in root.rglob("*") if f.is_file()}
    if files(original) != files(generated):
        raise ValueError("different compression source files")
    for f in files(original):
        data = (original / f).read_bytes()
        if adjust and str(f) == "deflate/buffer.rs":
            if data.count(b".try_into()") != 3:
                raise ValueError("recheck compression dictionaries")
            data = data.replace(b".try_into()", b".__rt_arr()") + b"\nuse ::rt_buf::ToArray as _;\n"
        if adjust and str(f) == "inflate/core.rs":
            for old, new in [(b"use ::core::cell::Cell;", b""),
                             (b"Cell::from_mut(out_slice).as_slice_of_cells()", b"::rt_buf::view(out_slice)")]:
                if data.count(old) != 1:
                    raise ValueError("recheck decompression overlap handling")
                data = data.replace(old, new.ljust(len(old)))
        if data != (generated / f).read_bytes():
            raise ValueError(("unexpected source change", f))


def inputs(path):
    manifest = json.loads((path / "invocation.json").read_bytes())
    if (manifest["status"] != "succeeded" or manifest["id"] != path.name
            or manifest["args"] != ["probe", "miniz_oxide", "--release"]):
        raise ValueError("run a successful release probe for miniz_oxide")

    def read(name):
        raw = (path / name).read_bytes()
        if sha256(raw).hexdigest() != manifest["sha256"][name]:
            raise ValueError(("changed input", name))
        return json.loads(raw)

    plan = read("plan.json")
    units = read("cargo-units.json")["units"]
    probe = read("buffer-probe.json")
    label = probe["label"]
    helper = package(label, "rt_buf")
    source = (ROOT / "src/buffers/library.rs").read_bytes()
    forms = plan["source_forms"]
    if (set(plan["packages"]) != set(FEATURES) or len(units) != len(FEATURES)
            or {unit["target"]["name"] for unit in units} != set(FEATURES)
            or read("probes.json") != {n: {"stage": "passed MIR"} for n in FEATURES}
            or probe["status"] != {"stage": "passed MIR"} or forms["root_counts"] != {"rust_rs": 2}
            or set(forms["support"]) != {label} or forms["support"][label]["used_by"] != ["miniz_oxide"]
            or (helper / "src/lib.rs").read_bytes() != source):
        raise ValueError("wrong compression graph or support source")
    expected = {}
    labels = {}
    for unit in units:
        name = unit["target"]["name"]
        info = plan["packages"][name]
        if (info["package_id"] != unit["pkg_id"] or info["features"] != FEATURES[name]
                or unit["features"] != FEATURES[name] or info["cargo_profile"] != unit["profile"]
                or unit["platform"] != TARGET or unit["profile"]["name"] != "release"
                or unit["profile"]["debug_assertions"] or unit["profile"]["overflow_checks"]):
            raise ValueError(("wrong release unit", name))
        src = Path(unit["target"]["src_path"]).parent
        labels[name] = info["label"]
        generated = package(labels[name], name)
        same_sources(src, generated / "src", name == "miniz_oxide")
        expected[name] = dict(package_id=unit["pkg_id"], features=unit["features"], original_sha256=tree_hash(src))
    mz = package(labels["miniz_oxide"], "miniz_oxide")
    edit, = plan["packages"]["miniz_oxide"]["transformations"]
    support = {"library": label, "implementation_sha256": sha256(source).hexdigest()}
    if (edit["rule"] != "slice conversions" or not edit["fixed_width"] or len(edit["sites"]) != 4
            or edit["support"] != support or plan["packages"]["adler2"]["transformations"]
            or json.loads((mz / "buffers.json").read_bytes()) != support):
        raise ValueError("re-review conversions")
    return labels | {"rt_buf": label}, expected, client()


def controls(folder, labels, expected, source, control):
    rust = folder / "rust"
    adapted = folder / "adapted"
    original = compiler(["miniz_oxide", zlib_release.REQUEST], ["miniz_oxide", "zlib_rs"],
                        expected=expected | zlib_release.EXPECTED)
    subprocess.run([*original, "-", "-o", rust], input=source, check=True)
    # Compile miniz, its support library and the Rust-compilable codec
    # intermediate before applying Rattle-only register and import syntax.
    args = [original[0], "--target", TARGET, "-O", "-Ccodegen-units=1", "-L", f"dependency={folder}"]
    imports = []
    for name in ("adler2", "rt_buf", "miniz_oxide"):
        path = package(labels[name], name) / "src/lib.rs"
        library = folder / f"lib{name}.rlib"
        edition = "2024" if name == "rt_buf" else "2021"
        flags = [f'--cfg=feature="{f}"' for f in FEATURES.get(name, [])]
        subprocess.run([*args, f"--edition={edition}", "--crate-type=rlib", "--crate-name", name, *flags,
                        *imports, path, "-o", library], check=True)
        imports.extend(["--extern", f"{name}={library}"])
    imports.extend(zlib_release.control_args(original[0], control, folder))
    subprocess.run([*args, "--edition=2024", "-Clto=thin", *imports, "-", "-o", adapted], input=source, check=True)
    return rust, adapted


def run(path, zlib):
    checksum, control = zlib_release.inputs(zlib)
    labels, expected, source = inputs(path)
    samples = list(cases())
    requests = b"".join(sample.request() for sample in samples)
    print("client", sha256(source).hexdigest(), "cases", len(samples),
          "expected failures", sum(s.expected is None for s in samples),
          "input", len(requests), sha256(requests).hexdigest(), flush=True)
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="compression_") as stage):
        root = Path(tmp)
        rust, adapted = controls(root, labels, expected, source, control)
        (Path(stage) / "client.rs").write_bytes(source)
        translated = zlib_release.runtime(
            Path(stage), "compress", source, [labels["miniz_oxide"], labels["rt_buf"], checksum],
            [checksum, labels["rt_buf"]])
        reference = None
        ends = []
        for program in (rust, adapted, translated):
            for _ in range(2):
                with tempfile.TemporaryDirectory(dir=tmp) as work:
                    Path(work, "requests.bin").write_bytes(requests)
                    result = subprocess.run([program], cwd=work, check=True, capture_output=True, timeout=60)
                    if result.stdout or result.stderr or Path(work, "requests.bin").read_bytes() != requests:
                        raise ValueError(("unexpected I/O", program, result.stderr[:200]))
                    answers = Path(work, "answers.bin").read_bytes()
                if reference is None:
                    ends = validate(samples, answers)
                    reference = answers
                elif answers != reference:
                    pos = next((i for i, (a, b) in enumerate(zip(answers, reference)) if a != b),
                               min(len(answers), len(reference)))
                    raise ValueError((program, "different byte", pos, "case", sum(n <= pos for n in ends)))
            print(program.name, "twice", len(reference), sha256(reference).hexdigest(), flush=True)
    if inputs(path) != (labels, expected, source) or zlib_release.inputs(zlib) != (checksum, control):
        raise ValueError("inputs changed during comparison")
    print("compression matched, unproved executable")


if __name__ == "__main__":
    run(*map(Path, sys.argv[1:]))
