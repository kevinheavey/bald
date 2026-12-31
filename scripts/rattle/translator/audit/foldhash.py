"""Exercise the exact release seed conversion in the locked foldhash library."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

from native_release import compiler
from research import binary
from verified import ROOT, WORKSPACE, package, single_release

REQUEST = "foldhash@0.1.5"
CLIENT = ROOT / "fixtures/foldhash.rs"


def inputs(path):
    entry, original, expected, _ = single_release(path, REQUEST, "foldhash")
    change, = entry["transformations"]
    site, = change["sites"]
    before = b"func_ptr as usize"
    after = b"::core::ptr::fn_addr(func_ptr as fn() -> _)"
    if (change["rule"] != "function address" or not site["reified"] or site["arity"]
            or site["file"] != "seed.rs" or site["before"].encode() != before or site["after"].encode() != after):
        raise ValueError("re-review the function address operation")
    dest = package(entry["label"], "foldhash") / "src"
    if {f.name for f in original.iterdir()} != {f.name for f in dest.iterdir()}:
        raise ValueError("different library files")
    for file in original.iterdir():
        source = file.read_bytes()
        if file.name == site["file"]:
            if source.count(before) != 1 or source.index(before) != site["byte"]:
                raise ValueError("wrong function address")
            source = source.replace(before, after)
        if source != (dest / file.name).read_bytes():
            raise ValueError(f"unexpected edit to {file.name}")
    return entry["label"], CLIENT.read_bytes(), expected


def run(path):
    label, source, expected = inputs(path)
    with (tempfile.TemporaryDirectory() as directory,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="address_") as scratch):
        args = compiler([REQUEST], ["foldhash"], expected={"foldhash": expected})
        rust = Path(directory) / "control"
        subprocess.run([*args, "-", "-o", rust], input=source, check=True)
        translated, proved = binary(Path(scratch), "address_control", source, [label])
        reference = None
        for program in (rust, translated, translated, rust):
            out = subprocess.run([program], check=True, capture_output=True, timeout=60)
            if out.stderr or (reference is not None and out.stdout != reference):
                raise ValueError((program, "output differs", out.stderr[:300]))
            reference = out.stdout
        lines = reference.splitlines()
        if len(lines) != 4608:
            raise ValueError("missing build-hasher cases")
        for n, line in enumerate(lines):
            i, x, y = map(int, line.split())
            if n != i or min(x, y) < 0 or max(x, y) >= 2**64:
                raise ValueError("invalid output row")
    if inputs(path) != (label, source, expected):
        raise ValueError("inputs changed during comparison")
    print("client", sha256(source).hexdigest(), "rows", len(lines), "bytes", len(reference),
          sha256(reference).hexdigest(), "matched twice, verdict", proved)


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve(strict=True))
