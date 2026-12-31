"""Compare native atomic operations and isolate Rattle client lowering failures."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from verified import ROOT, TARGET, WORKSPACE, package, report

FIXTURES = ROOT / "fixtures/reach"


def sources():
    result = report(ROOT / "target/reach/bald", "reach")
    if not result["libraries"]["crossbeam_utils"]["layout_validated"]:
        raise RuntimeError("missing layout validation")
    original = Path(result["expected_units"]["crossbeam_utils"]["source"])
    label = result["labels"]["crossbeam_utils"]
    print("Generated library", label, flush=True)
    return original, package(label, "crossbeam_utils") / "src/lib.rs"


def instructions(binary, symbol):
    if binary.name == "dispatch":
        symbol = f"dispatch::{symbol}"
    text = subprocess.check_output(["objdump", "-C", "-d", "-M", "intel", "--no-show-raw-insn",
                                    "--disassemble=" + symbol, binary], text=True)
    body = text.split(f"<{symbol}>:\n", 1)[1]
    result = []
    for line in body.splitlines():
        if not line.strip():
            break
        asm = line.split(":", 1)[1].split("#")[0].strip()
        if "[rip+" in asm and "ENTRY" not in line:
            raise RuntimeError(f"unexpected static target {line}")
        result.append(re.sub(r"\[rip\+0x[0-9a-f]+\]", "[ENTRY]", asm))
        if asm == "ret":
            return result
    raise RuntimeError(f"incomplete disassembly for {symbol}")


def typed(path, dest, key="ENTRY", ty="Entry", initial="first"):
    text = path.read_text()
    declaration = f"static {key}: AtomicCell<{ty}> = AtomicCell::new({initial});"
    if text.count(declaration) != 1:
        raise RuntimeError(f"unexpected static declaration in {path}")
    prototype = (FIXTURES / "typed.rs.in").read_text()
    for name, value in [("ENTRY", key), ("Entry", ty), ("first", initial)]:
        prototype = re.sub(r"\b" + name + r"\b", value, prototype)
    dest.write_text(text.replace(declaration, prototype))
    return dest


def native(root, source, alternate=False):
    rustc = ["rustc", "-O", "--target", TARGET]
    lib = root / "libcrossbeam_utils.rlib"
    subprocess.run([*rustc, "--edition=2021", "--crate-type=lib", "--crate-name", "crossbeam_utils",
                    "--cfg", 'feature="std"', "--cfg", 'feature="default"', "--cap-lints", "allow",
                    source, "-o", lib], check=True)
    for name in ["entry", "runtime", "dispatch"]:
        binary = root / name
        client = FIXTURES / (name + ".rs")
        if alternate and name != "runtime":
            client = typed(client, root / (name + ".rs"))
        subprocess.run([*rustc, "--edition=2024", "--extern", f"crossbeam_utils={lib}",
                        client, "-o", binary], check=True)
        out = subprocess.run([binary], capture_output=True, check=True, timeout=60)
        if name == "dispatch":
            panic = subprocess.run([binary, "panic"], capture_output=True, check=True, timeout=60)
            if (out.stdout != b"published 42, dropped 40001\n" or out.stderr
                    or panic.stdout != b"published 42, dropped 40003\n" or b"unwind the owning slot" not in panic.stderr):
                raise RuntimeError((out, panic))
    return {op: instructions(root / "dispatch", op) for op in ["read_entry", "write_entry", "swap_entry"]}


def clients(root, source):
    libs = "core,os,access,heap,global,alloc,std"
    args = ["--library-crates", libs, "--threads", "1", "--edition", "crossbeam_utils/2021",
            "--feature", "crossbeam_utils/default", "--feature", "crossbeam_utils/std"]
    for lib in libs.split(","):
        base = WORKSPACE / "bazel-bin/library" / lib / lib
        args.extend(["--interface", base.with_suffix(".rti"), "--codegen-interface", base.with_suffix(".rtc")])
    compiler = WORKSPACE / "build/rattle"
    interface, codegen = root / "check.rti", root / "check.rtc"
    subprocess.run([compiler, "interface", "--crate-name", "crossbeam_utils", "--output", interface,
                    "--codegen-output", codegen, *args, source], check=True)
    # Verify that Rattle actually evaluates the selected layout assertion.
    wrong = root / "wrong"
    shutil.copytree(source.parent, wrong)
    cell = wrong / "atomic/atomic_cell.rs"
    text = cell.read_text()
    positive = "const _: () = ::core::assert!(can_transmute::<"
    if text.count(positive) != 1:
        raise RuntimeError("cannot identify a unique positive layout assertion")
    cell.write_text(text.replace(positive, positive.replace("!(can", "!(!can")))
    check = subprocess.run([compiler, "mir", "--crate-name", "crossbeam_utils",
                            "--output", root / "wrong.mir", *args, wrong / "lib.rs"],
                           capture_output=True, text=True)
    diagnostic = check.stdout + check.stderr
    if not check.returncode or "computing this constant panics" not in diagnostic or "!can_transmute" not in diagnostic:
        raise RuntimeError(f"expected rejection of inverted layout assertion: {diagnostic}")
    print("Inverted layout assertion rejected", flush=True)
    args.extend(["--interface", interface, "--codegen-interface", codegen, "--edition", "entry/2024"])
    control = root / "empty.rs"
    control.write_text((FIXTURES / "initialized.rs").read_text().replace("new(42usize)", "uninit()"))
    failures = []
    alternate = typed(FIXTURES / "entry.rs", root / "typed.rs")
    for path in [control, alternate, *(FIXTURES / (name + ".rs") for name in ["runtime", "initialized", "entry"])]:
        out = subprocess.run([compiler, "mir", "--crate-name", "entry", "--output", root / (path.stem + ".mir"),
                              *args, path], capture_output=True, text=True)
        if out.returncode:
            print(out.stdout, out.stderr, flush=True)
            failures.append(path.name)
        else:
            print(path.name, "MIR passed", flush=True)
    if failures:
        raise SystemExit("Rattle client MIR failed for " + ", ".join(failures))


if __name__ == "__main__":
    before, after = sources()
    with tempfile.TemporaryDirectory() as scratch:
        root = Path(scratch)
        baseline = native(root, before)
        staged = native(root, after)
        alternate = native(root, after, alternate=True)
        if baseline != staged or baseline != alternate:
            raise RuntimeError(f"native instructions differ: {baseline} vs {staged} vs {alternate}")
        print("Matching optimized Rust", baseline, flush=True)
        clients(root, after)
