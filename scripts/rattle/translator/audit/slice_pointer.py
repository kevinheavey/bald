"""Run Bald's growth and shrinkage methods with both pointer representations."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile

from measure import measure
from research import binary
from slice_contract import check_library, verify
from verified import ROOT, TARGET, WORKSPACE, package

HERE = Path(__file__).resolve().parent
CLIENT = HERE / "slice_pointer.rs"
FIXTURES = ROOT / "fixtures"
ARENA = ROOT.parents[2] / "crates/bald-arena-core/src/lib.rs"
ROUNDS = 12_000_000


def reference():
    # Independently reconstruct the exact Rust input to the translator.
    source = ARENA.read_text()
    harness = (FIXTURES / "slice_arena.in").read_text()
    for marker, start, end in [
        ("// SIZE CHECK", "pub const MAX_ARENA_BYTES:", "#[inline(always)]\npub fn arena_array_size"),
        ("// ROUNDING", "#[inline(always)]\nfn rounded_valid_arena_size", "#[repr(C)]"),
        ("// CURSORS", "cur: Cell<*mut u8>,", "/// Destructor chain"),
        ("// ADJUSTMENTS", "/// Shrink the latest allocation", "/// mmap a zeroed block"),
    ]:
        if source.count(start) != 1 or harness.count(marker) != 1:
            raise ValueError(f"ambiguous input for {marker}")
        first = source.index(start)
        fragment = source[first:source.index(end, first)].rstrip()
        harness = harness.replace(marker, fragment)
    return (FIXTURES / "slice_pointer.rs").read_bytes() + b"\n" + harness.encode()


def stage(original):
    command = ["cargo", "test", "-j1", "--locked", "slice_ptr::tests::stage_slice_pointer",
               "--", "--ignored", "--exact", "--show-output"]
    staged = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE)
    print("\n".join(line for line in staged.stdout.decode().splitlines()
                    if not line.startswith("wide control ")), flush=True)
    staged.check_returncode()
    (stamp, raw, sites), = re.findall(rb"^wide evidence ([0-9a-f]{64}) (\S+) (\d+)$", staged.stdout, re.M)
    label = raw.decode()
    if stamp.decode() != sha256(original).hexdigest() or int(sites) != 21:
        raise ValueError(("unexpected Rust input or number of edits", stamp, sites))
    root = package(label, "wide")
    info = json.loads((root / "slice-pointer.json").read_bytes())
    helper = info["library"]
    check_library(info)
    nominal, = re.findall(rb"^wide control (.+)$", staged.stdout, re.M)
    source = json.loads(nominal).encode()
    return label, helper, (root / "src/lib.rs").read_bytes(), source


def rust(folder, source, client, pointer=None):
    folder.mkdir()
    flags = ["rustc", "--edition=2024", "-O", "--target", TARGET, "-L", f"dependency={folder}"]
    lib = folder / "libwide.rlib"
    exe = folder / "client"
    args = []
    if pointer is not None:
        dep = folder / "librt_slice_ptr.rlib"
        subprocess.run([*flags, "--crate-name", "rt_slice_ptr", "--crate-type=rlib",
                        "-", "-o", dep], input=pointer, check=True)
        args = ["--extern", f"rt_slice_ptr={dep}"]
    subprocess.run([*flags, *args, "--crate-name", "wide", "--crate-type=rlib",
                    "-", "-o", lib], input=source, check=True)
    subprocess.run([*flags, "--extern", f"wide={lib}", "-", "-o", exe], input=client, check=True)
    return exe


def machine(binary):
    symbol = "wide::arena::extend"
    table = subprocess.check_output(["nm", "-CS", binary], text=True)
    line, = [s for s in table.splitlines() if s.endswith(" " + symbol)]
    addr, size, kind, _ = line.split()
    start, length = int(addr, 16), int(size, 16)
    listing = subprocess.check_output(["objdump", "-Cd", "--no-show-raw-insn", "-Mintel",
                                       f"--start-address={start}", f"--stop-address={start+length}",
                                       binary], text=True)
    instructions = [op for op in listing.splitlines() if re.match(r"^\s*[0-9a-f]+:\s+", op)]
    calls = [op for op in instructions if re.search(r"\bcall[q]?\s", op)]
    if (kind not in ("T", "t") or not any(op.endswith("ret") for op in instructions)
            or any("rt_slice_ptr::" in op for op in instructions)):
        raise ValueError(("unexpected arena function", listing))
    return {"bytes": length, "instructions": len(instructions), "calls": calls}


def check(program):
    for _ in range(2):
        result = subprocess.run([program], check=True, capture_output=True, timeout=60)
        if result.stdout != b"3104 4288\n" or result.stderr:
            raise ValueError(("arena observations changed", result))
    overflow = subprocess.run([program, str(2**64 - 1), "1"], capture_output=True, timeout=10)
    if (not overflow.returncode or overflow.stdout
            or b"link arena allocation exceeds the addressable slice size" not in overflow.stderr):
        raise ValueError(("missing size rejection", overflow))
    return machine(program)


def main():
    original, client = reference(), CLIENT.read_bytes()
    label, helper, generated, pointer = stage(original)
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="wide_run_") as bazel):
        tmp = Path(tmp)
        verify(Path(bazel), helper)
        translated, proved = binary(Path(bazel), "wide_client", client, [label, helper])
        programs = {"rust": rust(tmp / "original", original, client),
                    "rewritten": rust(tmp / "rewritten", generated, client, pointer),
                    "rattle": translated}
        print(json.dumps({"verdict": proved, "repeated": 2, "grown": 3104, "declined": 9312,
                          "shrink_then_grow": 4288, "size_overflow": "rejected",
                          "extend": {key: check(path) for key, path in programs.items()}}), flush=True)
        for request, result in [(56, 112), (31, 32), (96, 32)]:
            measure(programs, f"{ROUNDS*result}\n".encode(), args=[str(request), str(ROUNDS)])
        package(label, "wide")
        package(helper, "rt_slice_ptr")
        if reference() != original or CLIENT.read_bytes() != client:
            raise ValueError("changed input during arena comparison")


if __name__ == "__main__":
    main()
