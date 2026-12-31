"""Compare Linux paths and all Windows prefix variants with Rust 1.100."""
from collections import Counter
from hashlib import sha256
import itertools
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from native_release import compiler
from research import binary
from verified import ROOT, TARGET, WORKSPACE, package, release_probe, tree_hash

PACKAGE = "bald-chroot"
NAME = "bald_chroot"
HELPER = "rt_prefix"
DIR = Path(__file__).parent
SUPPORT = ROOT / "src/path_prefix/lib.rs"
# rust-lang/rust at 0ef1bc386059596dada8fb65b50425aab2ea637a,
# library/std/src/sys/path/windows_prefix.rs
REFERENCE = "e45056e966a8871e60dfdaab31d4cdde30e40684b34f65daaa5ed594dc393fe9"
PRELUDE = rb"""
pub use std::{ffi, path};
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt as _;
use std::path::Prefix;
fn is_sep_byte(c: u8) -> bool { c == b'\\' || c == b'/' }
fn is_verbatim_sep(c: u8) -> bool { c == b'\\' }
fn decode(s: &OsStr) -> Option<Prefix<'_>> { upstream::parse_prefix(s) }
mod upstream {
"""


def kinds():
    result = set()
    for size in range(5):
        for word in itertools.product(b"\\/.:?\x00aA9\xff", repeat=size):
            result.add(bytes(word))
    ends = [b"", b".", b"..", b"C:", b"c:more", b"z:/", b"e:\\", b"COM42", b"?", b"\x80\xff", b"a/b",
            b"UNC", b"UNC\\", b"unc/", b"UNC/host", "δοκιμή".encode(), "主机".encode()]
    for a, b, c in itertools.product((b"/", b"\\"), repeat=3):
        for tag in [b"", b"." + c, b"?" + c, b"?\\UNC" + c]:
            for one, sep, two, suffix in itertools.product(ends, (b"\\", b"/", b"", b"\\\\"), ends,
                                                            (b"", b"\\dir", b"/more")):
                result.add(a + b + tag + one + sep + two + suffix)
    for n in range(256):
        for mark, tail in itertools.product((b"", b"\\\\?\\", b"\\\\.\\", b"\\\\?\\UNC\\"),
                                             (b":", b":foo", b":\\", b"/share")):
            result.add(mark + bytes([n]) + tail)
    return sorted(result)


def packed(records):
    return b"".join(struct.pack("<I", len(s)) + s for s in records)


def independent(folder, inputs, implementation, driver, path=None):
    rust = folder / "rust_kinds"
    if path:
        official = path.read_bytes()
        if sha256(official).hexdigest() != REFERENCE:
            raise ValueError("unexpected Rust prefix parser revision")
        implementation = PRELUDE + official + b"\n}\n"
    subprocess.run(["rustc", "--edition=2024", "-O", "--crate-name", "check_kinds", "-o", rust, "-"],
                   input=implementation + b"\n" + driver, check=True)
    return observed(rust, inputs)


def observed(program, path):
    run = subprocess.run([program, path], check=True, capture_output=True, timeout=60)
    if run.stderr or not run.stdout:
        raise ValueError((program, run.stderr[:1024]))
    return run.stdout


def histogram(paths, raw):
    cursor, bins = 0, Counter()
    for _ in paths:
        tag = raw[cursor]
        cursor += 1
        bins[tag] += 1
        if tag in (1, 2):
            if not 65 <= raw[cursor] <= 90:
                raise ValueError("invalid drive letter")
            cursor += 1
        elif tag > 6:
            raise ValueError("invalid prefix tag")
        else:
            for _ in range(0 if tag == 0 else (1 if tag <= 4 else 2)):
                cursor += 4 + struct.unpack_from("<I", raw, cursor)[0]
    if cursor != len(raw) or set(bins) != set(range(7)):
        raise ValueError("missing prefix responses")
    return dict(sorted(bins.items()))

def inputs(run):
    meta, read = release_probe(run, PACKAGE)
    plan = read("plan.json")
    unit, = read("cargo-units.json")["units"]
    entry = plan["packages"][PACKAGE]
    original = ROOT.parents[2] / "crates" / PACKAGE / "src"
    if (meta["status"] != "succeeded" or set(plan["packages"]) != {PACKAGE}
            or plan["target"] != TARGET or plan["roots"] != [PACKAGE]
            or not entry["eligible"] or entry["external"] or entry["features"]
            or unit["target"]["name"] != NAME or unit["features"]
            or unit["platform"] != TARGET or unit["profile"]["name"] != "release"
            or unit["profile"] != entry["cargo_profile"] or unit["pkg_id"] != entry["package_id"]
            or Path(unit["target"]["src_path"]) != original / "lib.rs"
            or read("probes.json") != {PACKAGE: {"stage": "passed MIR"}}):
        raise ValueError("expected a complete Bald chroot release probe")
    dependency(read, entry, original)
    expected = {NAME: dict(original_sha256=tree_hash(original), package_id=unit["pkg_id"], features=[])}
    return entry["label"], expected, SUPPORT.read_bytes()


def dependency(read, entry, original):
    staged = package(entry["label"], NAME)
    change, = entry["transformations"]
    dep = change["support"]
    library = package(dep["library"], HELPER)
    if (dep != json.loads((staged / "path-prefix.json").read_bytes()) or dep["target"] != TARGET
            or dep["source_sha256"] != sha256(SUPPORT.read_bytes()).hexdigest()
            or (library / "src/lib.rs").read_bytes() != SUPPORT.read_bytes()
            or read("prefix-probe.json") != {"label": dep["library"], "status": {"stage": "passed MIR"}}
            or change["rule"] != "path prefix matching" or change["calls"] != 1
            or len(change["rust_mir_sha256"]) != 2 or dep["library"] not in (staged / "BUILD.bazel").read_text()):
        raise ValueError("unexpected path prefix helper")
    before = (original / "lib.rs").read_bytes()
    after = (staged / "src/lib.rs").read_bytes()
    old = "use std::path::Prefix;"
    new = "use ::rt_prefix::Prefix; #[expect(unused_imports)] use ::rt_prefix::Kind as _;"
    site = dict(before=old, after=new, byte=before.index(old.encode()), file="lib.rs")
    if (before.count(old.encode()) != 1 or change["sites"] != [site]
            or before.replace(old.encode(), new.encode()) != after
            or any([f.name for f in path.iterdir()] != ["lib.rs"] for path in (original, staged / "src", library / "src"))):
        raise ValueError("unexpected path source change")


def linux():
    names = [b"", b".", b"..", b"usr", b"a.o", b"x\\y", b"\xff", b"\x00", b"lib64", b"C:", "文件".encode()]
    cases = {b"//usr//lib/./../lib64//crt1.o", b"/../../etc/passwd", b"../../..", b"/" + b"../" * 512,
             b"//host/share", b"\\root\\a.o", b"/x" * 4096, b"//", b"/"}
    for size in range(4):
        for parts in itertools.product(names, repeat=size):
            for start, sep, end in itertools.product((b"", b"/", b"//"), (b"/", b"//"), (b"", b"/.")):
                cases.add(start + sep.join(parts) + end)
    return sorted(cases)


def linux_counts(cases, data):
    n = owned = 0
    for path in cases:
        for base in (None, b"/sys-root", b"../..", b""):
            flag, size = struct.unpack_from("<BI", data, n)
            n += 5
            if flag != (base is not None and path.startswith(b"/")):
                raise ValueError("changed path ownership")
            if not flag and data[n:n + size] != path:
                raise ValueError("changed borrowed spelling")
            n += size
            owned += flag
    if n != len(data):
        raise ValueError("incomplete case stream")
    return dict(owned=owned, borrowed=4 * len(cases) - owned)



def compare(folder, name, text, labels, data, inputs, reference):
    exe, proved = binary(folder, name, text, labels)
    if not proved:
        raise ValueError("strict path checks must pass")
    for _ in range(2):
        if observed(exe, inputs) != reference:
            raise ValueError(f"runtime mismatch for {name}")
    if inputs.read_bytes() != data:
        raise ValueError("input changed")
    print(name, "matched twice", len(reference), sha256(reference).hexdigest(), flush=True)


def audit(run, upstream=None):
    first = inputs(run)
    label, expected, helper = first
    harness = (DIR / "path_kinds.rs").read_bytes()
    client = (DIR / "path_chroot.rs").read_bytes()
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="paths_") as stage):
        directory = Path(tmp)
        records = kinds()
        data = packed(records)
        file = directory / "cases"
        file.write_bytes(data)
        answer = independent(directory, file, helper, harness, upstream)
        # Pin both streams even when the installed toolchain lacks rust-src.
        if (sha256(data).hexdigest() != "3f8a8b5c5ff21a62db61018238d99cb72cdf1d584f328cde70638cdd0287fc63"
                or sha256(answer).hexdigest() != "7dea603a13c96ff54ad55676f550ea5b2ec426a362aa28155fd1427022f43dfa"):
            raise ValueError("prefix cases differ from Rust 1.100.0")
        print("prefix records", len(records), histogram(records, answer), "upstream", bool(upstream), flush=True)
        compare(Path(stage), "check_kinds", helper + b"\n" + harness, [], data, file, answer)
        records = sorted(set(records).union(linux()))
        data = packed(records)
        file.write_bytes(data)
        args = compiler([PACKAGE], [NAME], expected=expected)
        native = directory / "chroot"
        subprocess.run([*args, "--crate-name=check_chroot", "-", "-o", native], input=client, check=True)
        answer = observed(native, file)
        print("Linux paths", len(records), linux_counts(records, answer), flush=True)
        compare(Path(stage), "check_chroot", client, [label], data, file, answer)
    if (inputs(run) != first or (DIR / "path_kinds.rs").read_bytes() != harness
            or (DIR / "path_chroot.rs").read_bytes() != client):
        raise ValueError("path inputs changed during comparison")


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3):
        raise SystemExit("path_prefix.py RUN [windows_prefix.rs]")
    audit(Path(sys.argv[1]).resolve(strict=True), Path(sys.argv[2]) if len(sys.argv) == 3 else None)
