"""Prove and exercise the validator's selected Zstd content checksum."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import content_cases as cases
import content_frames
import dwarf_release as release
import native_release
from measure import digest
from research import bazel, failures
from section_source import once
from verified import TARGET, WORKSPACE, package, tree_hash

CASE = Path(__file__).resolve().with_suffix("")
SOURCE = "c644234b948126d259d80719013f05632f9edb553ec76fdd1526f1322020cd15"


def project(text):
    """Keep the initialized private scratch array in its byte view.

    The two views have no padding or invalid bit patterns. Alignment, size,
    the four lanes in Debug and the contents of *unused* bytes (PartialEq)
    matter too. Never rewrite a general transmute or unaligned load.
    """
    if sha256(text.encode()).hexdigest() != SOURCE:
        raise ValueError("review xxhash64 projection against the selected source")
    for old, new in (
        ("struct BufferData(Lanes);", "#[repr(align(8))]\nstruct BufferData(Bytes);"),
        ("Self([0; 4])", "Self([0; 32])"),
        ("// SAFETY[bytes]: The alignment of `u64` is at least that of\n"
         "        // `u8` and all the values are initialized.\n"
         "        unsafe { &*self.0.as_ptr().cast() }", "&self.0"),
        ("// SAFETY: See SAFETY[bytes]\n        unsafe { &mut *self.0.as_mut_ptr().cast() }", "&mut self.0"),
        ("f.debug_list().entries(self.0.iter()).finish()", "f.debug_list().entries(read_lanes(&self.0).iter()).finish()"),
        ("(Option<&Lanes>,", "(Option<Lanes>,"),
        ("(Some(&self.data.0), rest)", "(Some(read_lanes(&self.data.0)), rest)"),
        ("if let Some(&lanes) = buffered_lanes", "if let Some(lanes) = buffered_lanes"),
        ("// SAFETY: We have the right number of bytes and are\n"
         "            // handling the unaligned case.\n"
         "            let lanes = unsafe { chunk.as_ptr().cast::<Lanes>().read_unaligned() };",
         "let lanes = read_lanes(chunk);"),
    ):
        text = once(text, old, new)
    return text + "\nuse crate::stripe::read_lanes;\n"


def stage(root, label):
    library = root / "twox_hash"
    shutil.copytree(package(label, "twox_hash"), library)
    src = library / "src"
    body = src / "xxhash64.rs"
    body.write_text(project(body.read_text()))
    top = src / "lib.rs"
    top.write_text(top.read_text() + "\nmod stripe;\n")
    shutil.copyfile(CASE / "stripe.rt", src / "stripe.rt")
    shutil.copytree(CASE / "proofs", library / "proofs")
    with (library / "BUILD.bazel").open("a") as file:
        file.write('rattle_test(name="check", crate=":twox_hash")\n')

    app = root / "xxclient"
    (app / "src").mkdir(parents=True)
    shutil.copyfile(CASE / "drive.rs", app / "src/main.rs")
    (app / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_binary")\n'
        'rattle_binary(name="xxclient", crate_edition="2024", debug_assertions=False, '
        'const_eval=True, o3=True, proved=True, fallback=False, '
        f'deps=["//library/std", "//{root.name}/twox_hash"])\n')
    return library


def rust_projection(work, library, compiler):
    source = work / "src"
    shutil.copytree(library / "src", source)
    helper = source / "stripe.rt"
    code = helper.read_text()
    # Drop the ghost imports and the specification, keeping the actual body.
    signature = once(code[code.index("#[inline(always)]"):code.index("    ensures")], "#[total]\n", "")
    helper.with_suffix(".rs").write_text(signature.rstrip() + " " + code[code.index("\n{\n") + 1:])
    helper.unlink()
    trial = work / "libtwox_hash.rlib"
    subprocess.run([compiler, "--edition=2021", "--target", TARGET, "--crate-name=twox_hash",
                    '--cfg=feature="xxhash64"', "--crate-type=rlib", "-O", "-Cembed-bitcode=yes",
                    source / "lib.rs", "-o", trial], check=True)
    return trial


def controls(work, library, needed):
    flags, _, objects = native_release.build([release.ROOT_CRATE], ["twox_hash"], expected=needed)
    stamp = {p: digest(p) for p in objects}
    trial = rust_projection(work, library, flags[0])
    projected = flags.copy()
    slot = projected.index("--extern") + 1
    if not projected[slot].startswith("twox_hash=") or projected.count("--extern") != 1:
        raise ValueError("unexpected checksum control library")
    projected[slot] = f"twox_hash={trial}"
    programs = {}
    for name, args in (("cargo", flags), ("rust_bytes", projected)):
        path = work / name
        subprocess.run([*args, CASE / "drive.rs", "-o", path], check=True)
        programs[name] = path
    if stamp != {p: digest(p) for p in objects}:
        raise ValueError("Cargo libraries changed")
    return programs


def assembly(app):
    symbol = "twox_hash::xxhash64::impl-Accumulators::write_many"
    body = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", "--disassemble=" + symbol,
                                    app], text=True)
    # Inspect the selected x86-64-v3 code, including the formerly raw
    # unaligned read. Reject a byte-at-a-time loop or a helper call.
    for offset in ("", "0x8", "0x10", "0x18"):
        if not re.search(r"\bmov\s+" + offset + r"\(%rsi\),%r", body):
            raise ValueError(("missing packed word load", offset))
    if (body.count("imul") < 8 or len(re.findall(r"\brorx\s+\$0x21,", body)) < 4
            or re.search(r"\bcallq?\b", body)):
        raise ValueError("review XXH64 inner loop instructions")


def verify(root, library):
    stamp = tree_hash(root)
    label = f"//{root.name}/xxclient"
    app = WORKSPACE / "bazel-bin" / root.name / "xxclient/xxclient"

    def strict():
        result = bazel(label, check=False)
        if (result.returncode or tree_hash(root) != stamp or not app.with_suffix(".verdict").is_file()
                or app.with_suffix(".unproved").exists() or digest(app) != digest(app.with_suffix(".verdict"))):
            raise RuntimeError(result.stderr)
        return digest(app)

    good = strict()
    assembly(app)
    print("strict XXH64 executable and verdict", good, flush=True)
    header = f"//{root.name}/twox_hash"
    run = subprocess.run(["bazel", "test", "--jobs=1", "--test_output=all", "--cache_test_results=no",
                          header + ":check"], cwd=WORKSPACE, capture_output=True, text=True)
    output = run.stdout + run.stderr
    passed = re.findall(r"^ok\s+twox_hash::xxhash64::test::(\w+)$", output, re.MULTILINE)
    if run.returncode or len(passed) != 10 or len(set(passed)) != 10 or "10 passed, 0 failed" not in output:
        raise RuntimeError(output)
    print("10 upstream tests passed, inner loop uses word loads and multiply/rotate", flush=True)

    helper = library / "src/stripe.rt"
    original = helper.read_text()
    try:
        helper.write_text(once(original, "[a, b, c, d, e, f, g, h])", "[b, a, c, d, e, f, g, h])"))
        wrong = bazel(label, check=False)
    finally:
        helper.write_text(original)
    failed = failures(wrong.stderr) if wrong.returncode else {}
    if (header + ":twox_hash" not in failed or "proofs/Lib.antt:" not in wrong.stderr
            or "grind only (eq, drop_of_length-le" not in wrong.stderr
            or "compiler bug:" in wrong.stderr or "nothing named" in wrong.stderr):
        raise RuntimeError(("expected lane-order failure", wrong.stderr[:2400]))
    if strict() != good:
        raise ValueError("executable changed after restoring lane order")
    print("lane-order mutation rejected, identical verdict restored", flush=True)
    return app


def compare(work, programs):
    data, answers = cases.exercise()
    original = None
    programs_before = {name: digest(p) for name, p in programs.items()}
    for name, program in programs.items():
        for _ in range(2):
            with tempfile.TemporaryDirectory(dir=work) as temp:
                path = Path(temp)
                (path / "requests.bin").write_bytes(data)
                result = subprocess.run([program], cwd=path, capture_output=True, timeout=120)
                if (result.returncode or result.stdout or result.stderr or (path / "requests.bin").read_bytes() != data
                        or {p.name for p in path.iterdir()} != {"requests.bin", "answers.bin"}):
                    raise ValueError(("unexpected XXH64 process", name, result.returncode, result.stderr[:200]))
                out = (path / "answers.bin").read_bytes()
                cases.validate(out, answers)
                if original is None:
                    original = out
                elif out != original:
                    raise ValueError(("checksum, layout or Debug changed", name))
    if programs_before != {name: digest(p) for name, p in programs.items()}:
        raise ValueError("XXH64 binary changed")
    print(json.dumps(dict(binaries=programs_before, cases=len(answers), request_bytes=len(data),
                          reply_bytes=len(original), replies=sha256(original).hexdigest()), sort_keys=True), flush=True)


def run(report, *, frames=False, gdb=None):
    before = tree_hash(CASE)
    labels, needed = release.select(report)
    with (tempfile.TemporaryDirectory() as a,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="xxh_") as b):
        work, root = Path(a), Path(b)
        library = stage(root, labels["twox_hash"])
        stamp = tree_hash(root)
        programs = controls(work, library, needed)
        programs["strict_rattle"] = verify(root, library)
        compare(work, programs)
        if tree_hash(root) != stamp:
            raise ValueError("XXH64 sources changed")
        if frames or gdb:
            content_frames.run(root, labels, needed, gdb)
        if tree_hash(CASE) != before or release.select(report) != (labels, needed):
            raise ValueError("XXH64 inputs changed")
    print("matched Cargo Rust, projected Rust and strict Rattle twice, checked against system XXH64")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path, help="bald-validate-compression release probe directory")
    parser.add_argument("--frames", action="store_true", help="also rebind the validator and check Zstd frames")
    parser.add_argument("--gdb", help="trace XXH64 updates in the validator with this debugger (implies --frames)")
    args = parser.parse_args()
    run(args.probe.resolve(strict=True), frames=args.frames, gdb=args.gdb)
