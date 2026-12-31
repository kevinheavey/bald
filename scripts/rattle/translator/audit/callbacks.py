"""Check the translator's callback fixture, perturb its proofs and compare optimized dispatch."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from slot import disassemble, paired_samples, sample
from verified import ROOT, TARGET, WORKSPACE, package, tree_hash

FIXTURES = ROOT / "fixtures/reach"
TEST = "callbacks::tests::verified_dispatch_matches_native"
BUILD = """load("//bazel:rules.bzl", "rattle_binary")
rattle_binary(
    name = "cb_fixture",
    crate_edition = "2024",
    deps = ["//library/std"],
    const_eval = True,
    o3 = True,
    debug_assertions = False,
)
"""
# Each edit must reach the relevant proof in both configurations.
BREAK = {
    "nonempty": ("struct Stamp<T>(PhantomData<T>);", "struct Stamp<T>(PhantomData<T>, u8);",
                 "HasVariants stamp_type false fields", 1),
    "keep": ("Key(table.into_raw(),", "Key(NonNull::dangling(),",
             "object-hidden-impl-Table-T-D-into_raw-contract", 1),
    "dispatch": ("self.0.cast(), self.0", "self.0.cast(), NonNull::dangling()",
                 '(ptr p, table) [] "made"', 2),
}


def generate(source):
    result = subprocess.run(
        ["cargo", "test", "--locked", TEST, "--", "--ignored", "--exact", "--nocapture"],
        cwd=ROOT, stdout=subprocess.PIPE, text=True, check=True,
    )
    labels = re.findall(r"^callback fixture ([0-9a-f]+) (\S+)$", result.stdout, re.M)
    if len(labels) != 1 or labels[0][0] != sha256(source).hexdigest() or "1 passed; 0 failed" not in result.stdout:
        raise RuntimeError("missing or stale translated fixture\n" + result.stdout)
    print("generated", labels[0][1], flush=True)
    return package(labels[0][1], "cb_fixture")


def build(root, emitted, loop, mode):
    work = root / mode
    shutil.copytree(emitted, work)
    if tree_hash(work) != emitted.parent.name:
        raise RuntimeError("copy of emitted package changed")
    (work / "BUILD.bazel").write_text(BUILD)
    lib = work / "src/lib.rs"
    main = lib.rename(lib.with_name("main.rs"))
    main.write_bytes(main.read_bytes() + b"\n" + loop)
    if mode in BREAK:
        old, new, diagnostic, errors = BREAK[mode]
        module = work / "src/__rattle_callback.rt"
        text = module.read_text()
        if text.count(old) != 1:
            raise RuntimeError(f"ambiguous {mode} perturbation")
        module.write_text(text.replace(old, new))
    digest = tree_hash(work)
    label = f"//{root.name}/{mode}:cb_fixture"
    result = subprocess.run(
        ["bazel", "build", "--jobs=2", "--keep_going", label], cwd=WORKSPACE,
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if tree_hash(work) != digest:
        raise RuntimeError("changed callback inputs")
    if mode in BREAK:
        text = result.stdout
        failures = [line for line in text.splitlines() if line.startswith("ERROR: ") and "Checking the theorem" in line]
        for suffix in ("", ".tests"):
            if not any(f"{label}{suffix} " in line for line in failures):
                raise RuntimeError(f"missing theorem failure for {mode}{suffix}\n{text}")
        if (not result.returncode or text.count(f"/{mode}/proofs/CallbackFunctions.antt:") != 2 * errors
                or text.count(diagnostic) < 2 or len(re.findall(r"^error:", text, re.M)) != 2 * errors):
            raise RuntimeError(f"unexpected negative result for {mode}\n{text}")
        print("rejected", mode, "in library and test proofs", flush=True)
        return
    if result.returncode:
        raise RuntimeError(result.stdout)
    path = WORKSPACE / "bazel-bin" / root.name / mode / "cb_fixture"
    print("Rattle verdict passed, package", digest, "binary", sha256(path.read_bytes()).hexdigest(), flush=True)
    return path


def native(root, source, loop):
    driver = root / "native.rs"
    driver.write_bytes(source + b"\n" + loop)
    path = root / "native"
    subprocess.run(["rustc", "--edition=2024", "--crate-name", "cb_fixture", "--target", TARGET, "-O",
                    driver, "-o", path], cwd=ROOT, check=True)
    print("Rust binary", sha256(path.read_bytes()).hexdigest(), flush=True)
    return path


def check(programs, count):
    # The Rust optimizer can move the slot selection out of the loop. Do not
    # artificially disable that optimization in the performance comparison.
    symbols = {"Rust": "<cb_fixture::Handle>::apply", "Rattle": "cb_fixture::impl-Handle::apply"}
    for lang, program in programs.items():
        sample(program)
        main = disassemble(program, "cb_fixture::main")
        loop = disassemble(program, "cb_fixture::measure")
        call = disassemble(program, symbols[lang])
        if (main.count("<cb_fixture::measure>") != 2 or hex(count) not in loop
                or loop.count(f"<{symbols[lang]}>") != 1 or not re.search(r"\bj\w+.*<cb_fixture::measure\+", loop)):
            raise RuntimeError(f"{lang} loop changed\n{main}\n{loop}")
        hot = re.split(r"\bret\b", call, maxsplit=1)[0]
        if re.findall(r"\b(?:call|jmp)\s+(\S+)", hot) != ["rax"]:
            raise RuntimeError(f"{lang} indirect dispatch changed\n{call}")
        print(lang, "indirect dispatch", call.strip(), sep="\n", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bench", action="store_true", help="collect paired timings after checking the machine code")
    args = parser.parse_args()
    source = (FIXTURES / "callbacks.rs").read_bytes()
    loop = (FIXTURES / "callback_loop.rs").read_bytes()
    count = int(re.search(rb"while i < ([0-9_]+) ", loop)[1])
    emitted = generate(source)
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="callback_") as path:
        root = Path(path)
        programs = {"Rust": native(root, source, loop), "Rattle": build(root, emitted, loop, "positive")}
        check(programs, count)
        for key in BREAK:
            build(root, emitted, loop, key)
        if args.bench:
            paired_samples(programs, count * 2)


if __name__ == "__main__":
    main()
