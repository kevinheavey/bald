"""Execute the checked-in compression, section and ELF32 unit tests on the selected pool."""
import argparse
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import tempfile

import bald_codec_source as source
from measure import digest
from research import bazel
import shard_pool_release as pool
import shard_release as release
from verified import WORKSPACE, tree_hash
import volatile_pool
import zlib_release

EXTRA = ["bald_reloc_wire", "bald_elf_byteorder", "bald_input_be64", "bald_input_splice",
         "bald_input_ppc64_opd", "nix", "bald_relink_reuse", "bald_input_cache_state", "bald_env", "tempfile"]
PERSISTENT = {"reuse::tests::" + name for name in (
    "direct_writes_keep_the_shards_of_one_complete_stream",
    "cached_shards_match_uncached_streams_across_boundaries_and_levels",
    "edits_growth_shrinkage_and_algorithm_switches_preserve_streams",
    "repeated_edits_keep_only_the_current_compression_payloads",
    "small_sections_do_not_open_a_persistent_store",
    "rejected_direct_hit_retains_only_the_valid_reference_key",
)}
STORED = "stored::tests::stored_bytes_and_flush_markers_match_miniz_with_existing_prefixes"


def rust(root, args, sources=None):
    """Build the original --test roots with exactly the linker's Cargo libraries.

    Also build separate projected Rust tests. Its ELF library must use
    the paired decompressor, including the projected storage boundary.
    """
    root.mkdir()
    paths = source.PATHS
    if sources is not None:
        paths = {name: root / f"{name}.rs" for name in sources}
        for name, code in sources.items():
            paths[name].write_text(code)
    support = root / "libbald_test_support_par.rlib"
    subprocess.run([*args, "--crate-type=rlib", "--crate-name=" + source.SUPPORT,
                    paths[source.SUPPORT], "-o", support], check=True)
    tests = {}
    for name in source.COUNTS:
        flags = [f'--cfg=feature="{f}"' for f in source.FEATURES[name]]
        base = [*args, *flags, "--crate-name=" + name, paths[name]]
        if sources is not None:
            base.append("-Adead_code")  # Projected modules also serve non-test entry points.
        path = root / name
        subprocess.run([*base, "--test", "--extern", f"{source.SUPPORT}={support}", "-o", path], check=True)
        tests[name] = path
        if name == source.DECODE and sources is not None:
            decoder = root / f"lib{name}.rlib"
            subprocess.run([*base, "--crate-type=rlib", "-Cembed-bitcode=yes", "-o", decoder], check=True)
            old, = [a for a in args if a.startswith(name + "=")]
            args = [f"{name}={decoder}" if a == old else a for a in args]
    return tests


def linked(app, name):
    sections, symbols = (subprocess.check_output(["objdump", option, app], text=True) for option in ("-h", "-t"))
    names = {line.split()[-1] for line in symbols.splitlines() if ".rattle.text" in line}
    required = {"zlib_rs::adler32::avx2::adler32_avx2", "zlib_rs::inflate::inflate_fast_help_avx2"}
    if name == source.ENCODE:
        required = {"zstd_sys::ZSTD_compress2::adapter"}
        for method in ("zlib", "zstd", "raw_deflate_into", "compress_frame", "adler32_combine",
                       "stored::encode_into", "store::pack", "store::unpack"):
            required.add("bald_debug_compress::" + method)
    elif name == source.DECODE:
        volatile_pool.check_linked(app.read_bytes(), sections, symbols)
        required.update({"rayon_core::registry::main_loop", "zlib_rs::adler32::adler32_combine",
                         "bald_input_decompress::sharded_zlib", "bald_input_decompress::sharded_zstd",
                         "bald_input_decompress::deflate_piece", "bald_input_decompress::sections::parse_for_link"})
    else:
        required.add("bald_input_elf32::bald_input_be64::transcode")
        if not any(symbol.startswith("bald_input_elf32::widen_in#") for symbol in names):
            raise ValueError("missing translated ELF32 widening")
    if required - names or "shards_execute" in symbols or "libhost.so" in symbols:
        raise ValueError(("review test harness", required - names))


def binary(root, name):
    bazel(f"//{root}/{name}:suite")
    app = WORKSPACE / "bazel-bin" / root / name / "suite_harness"
    if (not app.with_suffix(".unproved").is_file() or app.with_suffix(".verdict").exists()
            or digest(app) != digest(app.with_suffix(".unproved"))):
        raise ValueError("unexpected test proof mode")
    linked(app, name)
    print("unproved harness", name, digest(app), flush=True)
    return app


def stock(root, listed):
    # Exercise the original source as a negative control, including its
    # seven-byte prefix. Only this assertion failure is a known gap.
    name = source.ENCODE
    app = binary(root.name + "/stock", name)
    ident = selection(name, listed, app.with_name(f"{name}.tests.test-list").read_text())[STORED]
    with tempfile.TemporaryDirectory() as work:
        result = subprocess.run([app, ident], cwd=work, capture_output=True, timeout=90)
        pattern = (rb"panicked at [^/]+/stock/bald_debug_compress/src/lib\.rs:\d+:\d+:\n"
                   rb"assertion failed: actual\.capacity\(\) <= expected\.capacity\(\)\n")
        if (result.returncode != -signal.SIGILL or result.stdout or list(Path(work).iterdir())
                or not re.fullmatch(pattern, result.stderr)):
            raise ValueError(("review stock prefix growth", result.returncode, result.stderr[:200]))
    print("stock prefix capacity control failed its expected assertion", flush=True)


def build(root, labels, helper):
    # Do not confuse these two known theorem failures with a check of
    # all the Rayon contracts, which may exceed the host proof memory.
    for name, check in [(helper, volatile_pool.check_proof), (labels["zlib_rs"], zlib_release.check_diagnostics)]:
        result = bazel(name, check=False)
        if not result.returncode:
            raise ValueError(("review new dependency proof", name))
        check(name, result.stderr)
        print("dependency theorem refused", name, flush=True)
    return {name: binary(root.name, name) for name in source.COUNTS}


def selection(name, listed, rattle):
    names, methods = [], {}
    for line in listed.splitlines():
        match = re.fullmatch(r"([\w:]+): test", line, re.ASCII)
        if not match or match[1] in names:
            raise ValueError(("unexpected Rust test", line))
        names.append(match[1])
    for line in rattle.splitlines():
        match = re.fullmatch(r"([a-f0-9]{1,16}) " + re.escape(name) + r"::([\w:]+)", line, re.ASCII)
        if not match or match[2] in methods or match[1] in methods.values():
            raise ValueError(("unexpected Rattle test", line))
        methods[match[2]] = match[1]
    if len(names) != source.COUNTS[name] or sorted(names) != sorted(methods):
        raise ValueError(("different unit tests", name, names, methods))
    return methods


def compare(work, root, controls, guests):
    env = dict(os.environ, RAYON_NUM_THREADS="4")
    with tempfile.TemporaryDirectory(dir=work) as name:
        cwd = Path(name)

        def invoke(path, *args, status=0):
            result = subprocess.run([path, *args], cwd=cwd, env=env, capture_output=True, timeout=90)
            if result.returncode != status or result.stderr or list(cwd.iterdir()):
                raise ValueError((path, args, result.returncode, result.stdout[:160], result.stderr[:200]))
            return result.stdout.decode()

        for unit, app in guests.items():
            paths = [group[unit] for group in controls]
            full, listed = [invoke(exe, "--list", "--format=terse") for exe in paths]
            extra = PERSISTENT if unit == source.ENCODE else set()
            raw = app.with_name(f"{unit}.tests.test-list").read_text()
            cases = selection(unit, listed, raw)
            if sorted(full.splitlines()) != sorted(case + ": test" for case in (cases.keys() | extra)):
                raise ValueError(("different Rust test names", unit))
            if extra:
                stock(root, listed)
            checks = {p: digest(p) for p in [app, *paths]}
            # Require the ordinary success status and check the harness's
            # distinct rejection of a nonexistent test identifier.
            if invoke(app, "missing", status=52):
                raise ValueError("unexpected unknown test output")
            for _ in range(2):
                for exe, names in zip(paths, [cases.keys() | extra, cases.keys()], strict=True):
                    output = invoke(exe, "--test-threads=1", "--color=never", "--format=pretty")
                    passed = re.findall(r"^test ([\w:]+) \.\.\. ok$", output, re.M)
                    line = f"test result: ok. {len(names)} passed; 0 failed; 0 ignored; 0 measured; 0 filtered out;"
                    if sorted(passed) != sorted(names) or line not in output:
                        raise ValueError(("incomplete Rust run", output))
                for key, ident in cases.items():
                    if invoke(app, ident, status=50):
                        raise ValueError(("unexpected Rattle output", unit, key))
            if checks != {p: digest(p) for p in checks} or app.with_name(f"{unit}.tests.test-list").read_text() != raw:
                raise ValueError("changed test binaries")
            print(unit, "passed twice", json.dumps(sorted(cases)), "additional Rust-only tests", len(extra), flush=True)


def run(report):
    resource.setrlimit(resource.RLIMIT_CORE, (0, resource.getrlimit(resource.RLIMIT_CORE)[1]))
    inputs = pool.inputs(report)
    required, labels, helper = inputs
    for name in source.COUNTS:
        if required[name]["features"] != source.FEATURES[name]:
            raise ValueError(("different test features", name))
    control, guest = source.sources(), source.sources(labels)
    roots = {k: tree_hash(path.parent) for k, path in source.PATHS.items()}
    print("test source directories", json.dumps(roots, sort_keys=True), flush=True)
    with (tempfile.TemporaryDirectory() as temp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="decompress_tests_") as name):
        work, root = Path(temp), Path(name)
        _, args, objects = release.oracle(work / "oracle", required, EXTRA)
        before = {p: digest(p) for p in objects}
        controls = [rust(work / "original", args), rust(work / "projected", args, control)]
        source.stage(root, labels, guest)
        stamp = tree_hash(root)
        compare(work, root, controls, build(root, labels, helper))
        if (tree_hash(root) != stamp or control != source.sources() or guest != source.sources(labels)
                or roots != {k: tree_hash(path.parent) for k, path in source.PATHS.items()}
                or before != {p: digest(p) for p in objects} or inputs != pool.inputs(report)):
            raise ValueError("changed decompression test inputs")
    print("matched 23 original Rust, focused Rust and unproved Rattle tests plus 6 Rust-only cache tests", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="three-root compression reach")
    run(parser.parse_args().report.resolve(strict=True))
