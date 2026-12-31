"""Exercise the release linker script path and byte-decoding implementation."""
from collections import Counter
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from native_release import compiler
import path_prefix as paths
from verified import package, release_probe, tree_hash, ROOT, TARGET, WORKSPACE

PACKAGE = "bald-script-text"
NAME = "bald_script_text"
CLIENT = Path(__file__).with_suffix(".rs")
MARKERS = (b"=", b"$SYSROOT", b"$" + b"{SYSROOT}")


def inputs(run):
    meta, read = release_probe(run, PACKAGE)
    plan = read("plan.json")
    entries = plan["packages"]
    units = read("cargo-units.json")["units"]
    if (meta["status"] != "succeeded" or set(entries) != {paths.PACKAGE, PACKAGE} or len(units) != 2
            or plan["roots"] != [PACKAGE] or plan["target"] != TARGET
            or read("probes.json") != {k: {"stage": "passed MIR"} for k in entries}):
        raise ValueError("expected complete release probe for the script path library")
    expected = {}
    for unit in units:
        name = unit["target"]["name"]
        key = name.replace("_", "-")
        entry = entries[key]
        original = ROOT.parents[2] / "crates" / key / "src"
        if (name in expected or unit["target"]["kind"] != ["lib"] or unit["features"] or entry["features"]
                or entry["external"] or not entry["eligible"] or entry["package_id"] != unit["pkg_id"]
                or unit["platform"] != TARGET or unit["profile"]["name"] != "release"
                or unit["profile"] != entry["cargo_profile"] or Path(unit["target"]["src_path"]) != original / "lib.rs"):
            raise ValueError("unexpected release graph")
        expected[name] = dict(original_sha256=tree_hash(original), package_id=entry["package_id"], features=[])
        if name == paths.NAME:
            paths.dependency(read, entry, original)
        else:
            check_script(entry, original)
    label = entries[PACKAGE]["label"]
    return expected, label, package(label, NAME) / "src/lib.rs", CLIENT.read_bytes()


def check_script(entry, original):
    change, = entry["transformations"]
    staged = package(entry["label"], NAME) / "src"
    old = (original / "lib.rs").read_bytes()
    a = "std::os::unix::ffi::OsStrExt::from_bytes"
    b = "::std::ffi::OsStr::from_bytes"
    sites = []
    for token in ("rest", "parent"):
        call = (a + "(" + token + ")").encode()
        sites.append(dict(file="lib.rs", before=a, after=b, byte=old.index(call)))
    for token in ("rest", "parent"):
        call = (a + "(" + token + ")").encode()
        replacement = ("{ use std::os::unix::ffi::OsStrExt as _; " + b + "(" + token + ") }").encode()
        old = old.replace(call, replacement, 1)
    if (change["rule"] != "Unix byte constructors" or change["checked"] != ["library", "test"]
            or change["sites"] != sites or old != (staged / "lib.rs").read_bytes()
            or (original / "replay.rs").read_bytes() != (staged / "replay.rs").read_bytes()
            or any(sorted(p.name for p in d.iterdir()) != ["lib.rs", "replay.rs"] for d in (staged, original))):
        raise ValueError("review change to script text")


def cases():
    records = {prefix + name for name in paths.linux() for prefix in (b"", *MARKERS)}
    for i in range(256):
        for head, tail in [(b"#", b"\nOUTPUT()"), (b"/*", b"*/file"), (b"/*", b"*"),
                           (b'"#', b'"'), (b"x#", b"\n"), (b":#", b""), (b"$SYSROOT/a/", b"/\xff"),
                           (b"=", b"/./file")]:
            records.add(head + bytes([i]) + tail)
    records.update([b"$", b"$SYSROO", b"$SYSROOTx", b"\xff=#/script", b"=///./root//",
                    b'/*\xff*/"#\xfe"', b'INCLUDE "\xff.o"', b"#\xff\nINCLUDE x.ld\n", b"/*\xff"])
    return sorted(records)


def inspect(corpus, reply):
    at = 0
    counts = Counter()
    for src in corpus:
        fields = []
        for _ in range(6):
            size, = struct.unpack_from("<I", reply, at)
            at += 4
            if size == 0xffffffff:
                fields.append(None)
            else:
                fields.append(reply[at:at+size])
                at += size
        parent, rest, tail, plain, slash, rooted = fields
        last = src.rfind(b"/")
        prefix = next((v for v in MARKERS if src.startswith(v)), None)
        expected = src[len(prefix):] if prefix else None
        if (parent != src[:(1 if last == 0 else max(last, 0))] or rest != expected
                or (tail is None) != (expected is None) or plain != (src if expected is None else expected)
                or rooted is None or slash is None):
            raise ValueError(f"unexpected path or sysroot semantics {src[:60]!r}")
        ok = reply[at]
        text = reply[at+1:at+1+len(src)]
        at += 1 + len(src)
        if ok > 1 or len(text) != len(src):
            raise ValueError("truncated decode result")
        try:
            src.decode("utf-8")
        except UnicodeDecodeError:
            counts["masked" if ok else "rejected"] += 1
        else:
            if not ok or text != src:
                raise ValueError("valid UTF-8 must be preserved")
            counts["unchanged"] += 1
        if ok:
            text.decode("utf-8")
        if any(x != y and (x < 128 or y != 32) for x, y in zip(src, text, strict=True)):
            raise ValueError("unexpected byte edit")
        if prefix:
            counts["prefixed"] += 1
    if at != len(reply) or set(counts) != {"unchanged", "masked", "rejected", "prefixed"}:
        raise ValueError("incomplete script coverage")
    return dict(counts)


def audit(run):
    before = inputs(run)
    expected, label, source, text = before
    corpus = cases()
    data = paths.packed(corpus)
    with (tempfile.TemporaryDirectory() as temp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="script_paths_") as stage):
        folder = Path(temp)
        cases_file = folder / "paths"
        cases_file.write_bytes(data)
        cargo = folder / "cargo"
        args = compiler([PACKAGE], [paths.NAME, NAME], expected=expected)
        subprocess.run([*args, CLIENT, "-o", cargo], check=True)
        reply = paths.observed(cargo, cases_file)
        summary = inspect(corpus, reply)
        print(f"{len(corpus)} cases {summary}", flush=True)
        # Keep the original Rust chroot dependency in this control to
        # measure the two constructor edits separately from the helper.
        if args[-2] != "--extern" or not args[-1].startswith(NAME + "="):
            raise ValueError("unexpected rustc arguments")
        lib = folder / f"lib{NAME}.rlib"
        subprocess.run([*args[:-2], "--crate-type=lib", f"--crate-name={NAME}", source, "-o", lib], check=True)
        generated = folder / "generated"
        subprocess.run([*args[:-1], f"{NAME}={lib}", CLIENT, "-o", generated], check=True)
        if paths.observed(cargo, cases_file) != reply or any(paths.observed(generated, cases_file) != reply for _ in range(2)):
            raise ValueError("changed Rust path or decoder behavior")
        paths.compare(Path(stage), "paths", text, [label], data, cases_file, reply)
        if inputs(run) != before:
            raise ValueError("changed script inputs")
        print("strict release client matched both Rust builds twice")


if __name__ == "__main__":
    audit(Path(sys.argv[1]).resolve())
