"""Stage and verify the complete selected ruzstd unit with checked ring and hash storage."""
from pathlib import Path
import re
import shutil
import subprocess

from codec_verdict import verify_pair
import content_sum
from research import bazel, failures
import ruzstd_claims as claims
import ruzstd_ring as ring
from section_source import checked, once
from verified import package

CASE = Path(__file__).with_name("ruzstd_frames")
DECODE = "a51131817133ea71b4da429d3af4a60e18ab397d880872015dfbc9e280401fdb"
COPY = "ruzstd::decoding::ringbuffer::impl-RingBuffer::extend_from_within_unchecked"
HASH = "twox_hash::xxhash64::impl-hash-Hasher-for-Hasher::write"
MUTATIONS = [
    ("ringbuffer", "&& copy_at_least <=", "&& copy_at_least != 0 && copy_at_least <=",
     "copy_bytes_overshooting-returns-clause-wrote k ok = grind"),
    ("decode_buffer", "got: self.dict_content.len(),", "got: bytes_from_dict,",
     "goal returns-then-bytes_from_dict-len-clause-short"),
]


def raw_proof(labels):
    result = bazel(labels["ruzstd"], check=False)
    expected = {"ruzstd": 16, "ruzstd.tests": 6, "twox_hash": 5, "twox_hash.tests": 5}
    actions = failures(result.stderr) if result.returncode else {}
    counts = {labels[k.split(".")[0]] + ":" + k: v for k, v in expected.items()}
    if ({k: v["errors"] for k, v in actions.items()} != counts
            or any(v["unresolved_names"] != (["zstd"] if k.endswith(":ruzstd.tests") else [])
                   for k, v in actions.items())):
        raise ValueError(("review raw decoder proof", actions))
    print("raw library and test failures", expected, flush=True)


def project(directory):
    buf = directory / "decode_buffer.rs"
    return ring.source(directory / "ringbuffer.rs"), ring.decode(checked(buf, DECODE))


def stage(root, labels, code):
    content_sum.stage(root, labels["twox_hash"])
    # The peer uses only the IO of the five affected tests and is never
    # a production dependency. It exercises the actual zstd dev package.
    dev = root / "zstd"
    (dev / "src").mkdir(parents=True)
    shutil.copyfile(CASE / "test_dependency.rs", dev / "src/lib.rs")
    (dev / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_library")\n'
        'package(default_visibility = ["//visibility:public"])\n'
        'rattle_library(name="zstd", crate_edition="2024", const_eval=True, debug_assertions=False, '
        'deps=["//library/std"])\n')

    library = root / "ruzstd"
    shutil.copytree(package(labels["ruzstd"], "ruzstd"), library)
    build = library / "BUILD.bazel"
    rules = once(build.read_text(), labels["twox_hash"], f"//{root.name}/twox_hash")
    rules = once(rules, "test_deps = []", f'test_deps = ["//{root.name}/zstd"]')
    build.write_text(rules + 'rattle_test(name="check", crate=":ruzstd", proved=True, o3=True, fallback=False)\n')
    directory = library / "src/decoding"
    annotated = claims.contracts(*project(directory))
    for name, unit in zip(("ringbuffer", "decode_buffer"), annotated, strict=True):
        (directory / (name + ".rs")).unlink()
        (directory / (name + ".rt")).write_text(unit)
    claims.proofs(library)

    app = root / "frames"
    (app / "src").mkdir(parents=True)
    (app / "src/main.rs").write_bytes(code)
    (app / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_binary")\n'
        'rattle_binary(name="frames", crate_edition="2024", const_eval=True, debug_assertions=False, '
        f'proved=True, o3=True, fallback=False, deps=["//library/std", "//{root.name}/ruzstd"])\n')


def transfers(app):
    assembly = subprocess.check_output(
        ["objdump", "-d", "--no-show-raw-insn", "--disassemble=" + COPY, app], text=True)
    loads = re.findall(r"\bvmovups\s+[^\n]*\),%xmm\d+", assembly)
    stores = re.findall(r"\bvmovups\s+%xmm\d+,[^\n]*\)", assembly)
    if min(len(loads), len(stores)) < 5:
        raise ValueError("review the selected u128 transfers")
    print("optimized 16-byte loads and stores in the ring copy", len(loads), len(stores), flush=True)


def machine(app):
    transfers(app)
    if HASH not in subprocess.check_output(["nm", app], text=True):
        raise ValueError("review the selected XXH64 updates")


def verify(root):
    changes = [(f"ruzstd/src/decoding/{file}.rt", old, new, reason) for file, old, new, reason in MUTATIONS]
    return verify_pair(root, "frames", "ruzstd", machine, changes)
