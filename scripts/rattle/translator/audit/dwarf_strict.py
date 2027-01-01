"""Check the validator's exact release codec and the Zstd preallocation test together."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import tempfile

from codec_verdict import verify_pair, verdict
import content_frames
import dwarf
import dwarf_bound as bound
import dwarf_cases as cases
import dwarf_release as release
import dwarf_segments as segments
import dwarf_source as source
from measure import digest
import miniz_library as library
import miniz_source as miniz
from research import bazel
from ruzstd_steps import Oracle
import ruzstd_strict as zstd
from section_source import once
import shard_pool
import shards
from verified import WORKSPACE, tree_hash


def client():
    raw = source.sources()
    elf = raw["elf/lib"]
    errors = source.region(elf, "#[derive(Debug)]\npub enum ReadError", "impl std::error::Error for ReadError {}")
    section = source.region(elf, "#[derive(Debug, Clone, Copy, PartialEq, Eq)]\npub struct Section",
                            "#[derive(Debug, Clone, Copy)]\npub struct Segment")
    debug = source.region(raw["bindings/debug"], "pub fn is_debug(", "fn debug_table(")
    binding = "pub " + source.module("debug", "use crate::bald_validate_elf::Section;\n" + debug)
    codec = raw["compression/codec"] + (source.CASE / "direct.rs").read_text()
    # Reuse the same wire protocol without building the byte search
    # required by prepare(). Retain all of codec.rs and is_debug.
    driver = (source.CASE / "drive.rs").read_text()
    for start, end, replacement in [
        ("    fn elf(", "fn append(", "}\n\n"),
        ("fn command(", "fn handle(", ""),
        ("        2 => {\n", "        3 => {\n", ""),
    ]:
        driver = once(driver, source.region(driver, start, end), replacement)
    driver = once(driver, "op, kind, align, stripped", "op, kind, align, _stripped")
    return "\n".join([
        source.module("codec", codec + "use crate::{bald_validate_elf, bald_validate_bindings};\n"),
        source.module("bald_validate_elf", errors + "impl std::error::Error for ReadError {}\n" + section),
        source.module("bald_validate_bindings", binding),
        "use codec as published;\nuse bald_validate_elf::{ReadError, Section};\n",
        driver,
    ])


def stage(root, labels, code):
    zstd.stage(root, labels, code.encode())
    src = miniz.stage(root, labels)
    build = root / "frames/BUILD.bazel"
    build.write_text(once(build.read_text(), '"//library/std"', f'"//library/std", "//{root.name}/miniz_oxide"'))
    return src, bound.stage(root, code)


def exercise(work, programs, oracle):
    bound.exercise({k: programs[k] for k in ("rust_bounded", "bounded")})
    for name, group in [("single", segments.samples), ("pair", segments.pairs), ("boundary", segments.boundaries)]:
        dwarf.compare(work, programs, (s.direct() for s in group(oracle)), name + "-direct")
        dwarf.compare(work, programs, (s.expansion() for s in group(oracle)), name + "-expand")
    for name, group in [
        ("deflate", segments.deflate()), ("trailer", content_frames.trailers()),
        ("streams", cases.streams(oracle)), ("corpus", cases.upstream_cases(oracle)),
        ("shrink", cases.shrink_cases()), ("sections", cases.expand_cases()),
    ]:
        dwarf.compare(work, programs, group, name)


def checked(root):
    # Check the original module, then the preallocation call in the same
    # graph. Require a linked executable verdict for each. The complete
    # miniz harness must use this graph's own feature selection.
    build = bazel(f"//{root.name}/frames", check=False)
    if build.returncode:
        raise RuntimeError(build.stderr)
    codec = WORKSPACE / "bazel-bin" / root.name / "frames/frames"
    before = verdict(codec)
    zstd.machine(codec)
    bounded, harness = verify_pair(root, "bounded", "miniz_oxide", zstd.machine, bound.mutations())
    if verdict(codec) != before:
        raise ValueError("changed validator executable")
    return dict(codec=codec, bounded=bounded), harness


def run(report, reader=None, gdb=None):
    assets = [source.CASE, miniz.CASE, bound.CASE, zstd.CASE, zstd.claims.CASE, zstd.content_sum.CASE]
    stamps = [tree_hash(path) for path in assets]
    labels, needed = release.select(report)
    code = client()
    oracle = Oracle()
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="dwarf_strict_") as dst):
        work, root = Path(tmp), Path(dst)
        src, rust = stage(root, labels, code)
        programs = release.controls(work, needed, source.build()[0], code, rust)
        tests = library.rust_tests(work, src, needed, request=release.ROOT_CRATE)
        miniz.annotate(src)
        stamp = tree_hash(root)
        verified, harness = checked(root)
        programs.update(verified)
        hashes = {k: digest(p) for k, p in programs.items()}
        print(json.dumps(dict(binaries=hashes, client=sha256(code.encode()).hexdigest()), sort_keys=True), flush=True)
        library.upstream(tests, harness)
        exercise(work, programs, oracle)
        if (stamp != tree_hash(root) or hashes != {k: digest(p) for k, p in programs.items()}
                or any(verdict(p) != hashes[k] for k, p in verified.items())):
            raise ValueError("changed build inputs or binaries during validator comparisons")
    print("matched validator codec, preallocation check, Cargo and both Rust controls twice", flush=True)
    if reader:
        with shard_pool.clients(reader) as (work, pool, _):
            shards.compare(work, pool, (s.read() for s in segments.all_segments(oracle)), "segments", callbacks=False)
            if gdb:
                segments.trace(work, gdb, pool["rattle_unproved"], oracle)
        print("matched the paired ELF sections on Cargo, Rust and the unproved translated pool twice", flush=True)
    if (stamps != [tree_hash(path) for path in assets] or client() != code
            or release.select(report) != (labels, needed)):
        raise ValueError("changed validator inputs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("validator", type=Path, help="bald-validate-compression release probe")
    parser.add_argument("--pool", type=Path, help="also exercise the input reader using the three-root release reach")
    parser.add_argument("--gdb", type=Path, help="also verify native bulk/streaming and fallback choices with --pool")
    args = parser.parse_args()
    if args.gdb and not args.pool:
        parser.error("--gdb needs --pool")
    run(args.validator.resolve(strict=True), args.pool and args.pool.resolve(strict=True), args.gdb)
