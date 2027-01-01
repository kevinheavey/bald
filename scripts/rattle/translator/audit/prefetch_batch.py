"""One foreign call per entire hinted walk, in an isolated timing fixture.

No rewrite uses this. Retain the exact Bald hint plus the same hot loop as
audit/prefetch.py. Only pass a shared, initialized byte slice for the
duration of a synchronous call. Never infer a cache hint from a checksum.
"""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

from measure import digest, measure
import prefetch
from research import bazel
from verified import WORKSPACE, tree_hash

EXPORT = """
// SAFETY: caller lends a live nonempty slice for this synchronous walk.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bald_walk(data: *const u8, size: usize, steps: usize) -> usize {
    let bytes = unsafe { core::slice::from_raw_parts(data, size) };
    walk(bytes, steps)
}
"""
CALL = """
unsafe extern "C" {
    fn bald_walk(data: *const u8, size: usize, steps: usize) -> usize;
}

fn walk(bytes: &[u8], steps: usize) -> usize {
    assert!(!bytes.is_empty());
    // SAFETY: the host reads only this slice and does not retain it.
    unsafe { bald_walk(bytes.as_ptr(), bytes.len(), steps) }
}
"""


def archive(folder, source):
    lib = folder / "libwalk.a"
    subprocess.run(["rustc", "--edition=2024", "--crate-type=staticlib", "--crate-name=hint",
                    "-O", "-Ccodegen-units=1", "-Cpanic=abort", "-", "-o", lib],
                   input=(source + EXPORT).encode(), check=True)
    return lib


def rust_client(folder, lib, source):
    binary = folder / "caller"
    subprocess.run(["rustc", "--edition=2024", "-O", "-Clto=thin", "-Ccodegen-units=1",
                    "--crate-name=caller", "-", "-o", binary, "-Clink-arg=" + str(lib)],
                   input=source.encode(), check=True)
    return binary


def rattle_client(root, source):
    (root / "src").mkdir()
    (root / "src/main.rs").write_text(source)
    (root / "BUILD.bazel").write_text('''load("//bazel:rules.bzl", "rattle_binary")
load("@rules_cc//cc:cc_import.bzl", "cc_import")
cc_import(name="walk", static_library="libwalk.a")
rattle_binary(name="caller", crate_edition="2024", const_eval=True, debug_assertions=False,
              o3=True, proved=False, fallback=False, cc_deps=[":walk"], deps=["//library/std"])
''')
    stamp = tree_hash(root)
    bazel(f"//{root.name}:caller")
    image = WORKSPACE / "bazel-bin" / root.name / "caller"
    if (tree_hash(root) != stamp or digest(image) != digest(image.with_suffix(".unproved"))
            or image.with_suffix(".verdict").exists()):
        raise ValueError("unexpected input change or proof status")
    print("UNPROVED Rattle caller, Rust walk", stamp, flush=True)
    return image


def check_reference(image, symbol):
    if not re.fullmatch(r"[a-z_]+", symbol):
        raise ValueError(symbol)
    listing = subprocess.check_output(["objdump", "-dC", "--no-show-raw-insn", image], text=True)
    # A PIE Rust client uses the address in its relocated GOT entry.
    # Resolve that entry to this exact symbol, never just any indirect call.
    refs = re.findall(rf"^\s*[0-9a-f]+:\s+(?:call|jmp)\s+.*<{symbol}>$", listing, re.M)
    address, _ = prefetch.instructions(image, symbol)
    relocations = subprocess.check_output(["readelf", "-rW", image], text=True)
    for slot in re.findall(r"^([0-9a-f]+)\s+[0-9a-f]+\s+R_X86_64_RELATIVE\s+"
                           + f"{address[0]:x}" + "$", relocations, re.M):
        refs.extend(re.findall(r"^\s*[0-9a-f]+:\s+(?:call|jmp)\s+\*.*# "
                               + f"{int(slot, 16):x}" + " ", listing, re.M))
    if len(refs) != 1:
        raise ValueError(f"expected one reference to {symbol}, found {refs}")


def inspect(image):
    prefetch.check(image, "inline")
    _, loop = prefetch.instructions(image, "hint::walk")
    _, entry = prefetch.instructions(image, "bald_walk")
    # A panic path out of the loop may call Rust. No other calls until
    # the conditional branch returning to its top.
    end = next(i for i, op in enumerate(loop) if op.startswith("add $0x29c0,"))
    start = loop.index("lea 0xa700(%rcx),%r9")
    if (loop[start:end + 1] != [
            "lea 0xa700(%rcx),%r9", "and %r8,%r9", "prefetcht0 (%rdi,%r9,1)",
            "cmp %rsi,%rcx", loop[start + 4], "movzbl (%rdi,%rcx,1),%r9d",
            "add %r9,%rax", "add $0x29c0,%rcx"]
            or not loop[start + 4].startswith("jae ")
            or "lea -0x1(%rsi),%r8" not in loop[:start]
            or any(op.startswith("call") for op in loop[:end + 1])
            or sum(prefetch.branches(op, "hint::walk") is not None for op in entry) != 1):
        raise ValueError((entry, loop))
    check_reference(image, "bald_walk")
    return [re.sub(r"[0-9a-f]+ <hint::walk", "<hint::walk", op) for op in loop[:end + 1]]


def audit(native_only):
    sources = prefetch.sources()
    hot, main = sources["inline"].split("fn main()")
    caller = CALL + "fn main()" + main
    with (tempfile.TemporaryDirectory() as temp,
          tempfile.TemporaryDirectory(dir=None if native_only else WORKSPACE, prefix="walk_batch_") as trial):
        folder = Path(temp)
        programs = {name: prefetch.native(folder, name, sources[name]) for name in ("inline", "call")}
        for name, image in programs.items():
            prefetch.check(image, name)
        lib = archive(Path(trial), hot)
        before = digest(lib)
        programs["batch"] = rust_client(folder, lib, caller)
        reference = inspect(programs["batch"])
        if not native_only:
            programs["mixed"] = rattle_client(Path(trial), caller)
            if inspect(programs["mixed"]) != reference:
                raise ValueError("hot instruction sequence differs across clients")
        # A data-identical control with a call per hint must fail the
        # inline instruction check, even though its checksum is identical.
        try:
            prefetch.check(programs["call"], "inline")
        except ValueError as error:
            if "call" not in str(error) or "hint::prefetch_t0" not in str(error):
                raise
        else:
            raise ValueError("a per-hint call escaped detection")
        for count, size in ((2**25, 16384), (2**23, 4 * 1024**2)):
            measure(programs, f"{count * 255 // 2}\n".encode(), args=[str(count), str(size)])
        if digest(lib) != before or prefetch.sources() != sources:
            raise ValueError("inputs changed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--native-only", action="store_true")
    audit(parser.parse_args().native_only)
