"""Bind checksum and stream experiments to reviewed release packages."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from adler_combine import EXPECTED, FEATURES, REQUEST
from research import bazel, failures, trial
from verified import ROOT, TARGET, package, report, single_release, tree_hash


TABLES = {
    "4": "21915c45d0e73a9a858869748d22c027a949ef6bcebfa54eb5f6a2cc1cae2ccf",
    "5": "0aceea520967a48ea3025519b5c3e8390f5c52264c2fc5ff550c2e22b08f9221",
    "6": "d815935f7637d2cab30841343966a092a40cfc2b69b950472c0506e897a454dd",
}


def selected(path):
    args = json.loads((path / "invocation.json").read_bytes())["args"]
    if args == ["reach", "bald", "zlib_rs", "--release"]:
        data = report(path, "reach")
        row = data["expected_units"]["zlib_rs"]
        if (data["flags"] != ["--release", "--bin", "bald"] or set(data["labels"]) != {"zlib_rs"}
                or data["comparison"]["units"] != len(data["expected_units"])
                or data["libraries"]["zlib_rs"]["decision"] != "application subset"):
            raise ValueError("unexpected release reachability result")
        unit = {k: row[k] for k in EXPECTED["zlib_rs"]}
        label = data["labels"]["zlib_rs"]
        original = Path(row["source"]).parent
        profile = row["profile"]
        item = data["libraries"]["zlib_rs"]
    else:
        item, original, unit, _ = single_release(path, REQUEST, "zlib_rs", FEATURES)
        if item["dependencies"]:
            raise ValueError("unexpected dependency in checksum probe")
        label, profile = item["label"], item["cargo_profile"]
    if (unit != EXPECTED["zlib_rs"] or profile["name"] != "release" or profile["opt_level"] != "3"
            or profile["debug_assertions"] or profile["overflow_checks"] or profile["panic"] != "unwind"):
        raise ValueError("wrong release checksum dependency")
    return label, original, item


def inputs(path):
    return check_inputs(*selected(path))


def packed_loop(data, edit, guest):
    """Accept only the two local changes whose operands were checked."""
    kinds = {
        "packed sum against zero": (b"_mm256_sad_epu8(vbuf, ZERO)", b"self::__codec_sum8(vbuf)"),
        "packed descending dot product": (
            b"let v_short_sum2 = _mm256_maddubs_epi16(vbuf, DOT2V); // sum 32 uint8s to 16 shorts\n"
            b"            let vsum2 = _mm256_madd_epi16(v_short_sum2, DOT3V);",
            b"let vsum2 = self::__codec_taps(vbuf, self::__codec_words(" + str(list(range(32, 0, -1))).encode() + b"));"
        ),
    }
    if guest.count((ROOT / "src/compression/adler.rs.in").read_bytes()) != 1:
        raise ValueError("wrong Adler SIMD operations")
    original = data
    for kind, (source, output) in kinds.items():
        site, = [e for e in edit["target_edits"] if e["kind"] == kind]
        if (site["file"] != "adler32/avx2.rs" or original.count(source) != 1
                or original.index(source) != site["byte"]
                or sha256(source).hexdigest() != site["original"] or sha256(output).hexdigest() != site["generated"]):
            raise ValueError(("unreviewed packed edit", kind))
        data = data.replace(source, output)
    return data


def check_inputs(label, original, item):
    target = package(label, "zlib_rs")
    edit, = [x for x in item["transformations"] if x["rule"] == "packed checksum codec"]
    host = edit["host"]
    control = target / "checksum_control"
    native = target / "checksum_host"
    fold = (original / "crc32/pclmulqdq.rs").read_bytes()
    if (tree_hash(control) != edit["control_sha256"] or tree_hash(native) != host["source_sha256"]
            or host["fold"] != "crc32/pclmulqdq.rs" or (native / "fold.rs").read_bytes() != fold
            or sha256(fold).hexdigest() != host["fold_sha256"]
            or host["features"] != FEATURES or edit["validated"] != ["library", "test"]
            or sorted(host["detectors"]) != sorted(["sse", "sse4.2", "sse4.1", "pclmulqdq",
                                                       "avx2", "bmi1", "bmi2", "avx512f"])
            or edit["constants"]["initializer_widths"] != [39, 61, 573]
            or edit["constants"]["table_sha256"] != TABLES or edit["tracked_references"] != 49
            or edit["constants"]["table_shape"] != [8, 256]
            or host["source_sha256"] != "04ac0c00c64bc0814c3e48aa4afdbff9ae0b2cb1afb71ca104946c8f68dc10d8"):
        raise ValueError("review host, private arrays or Rust control")
    for file in ["adler32.rs", "adler32/generic.rs", "inflate.rs", "adler32/avx2.rs", "cpu_features.rs"]:
        if (control / file).read_bytes() != (original / file).read_bytes():
            raise ValueError(("modified Rust control", file))
    guest = target / "src"
    for file in ["adler32.rs", "adler32/generic.rs"]:
        if (guest / file).read_bytes() != (original / file).read_bytes():
            raise ValueError(("modified checksum implementation", file))
    for file in ["inflate.rs", "adler32/avx2.rs", "deflate/slide_hash.rs"]:
        data = (original / file).read_bytes()
        for feature in (b"avx2", b"bmi2", b"bmi1"):
            attr = b'#[target_feature(enable = "' + feature + b'")]'
            data = data.replace(attr, b" " * len(attr))
        observed = (guest / file).read_bytes()
        if file == "adler32/avx2.rs":
            if sha256((original / file).read_bytes()).hexdigest() != (
                    "7aaa38f49d28d2a2259356e99538a77d4e945ab64822fa500fa7d1ed3c03740f"):
                raise ValueError("review the original Adler loop and vector constants")
            data = packed_loop(data, edit, observed)
            start = b"use crate::adler32::"
            data = data[data.index(start):]
            observed = observed[observed.index(start):]
        if observed != data:
            raise ValueError(("changed packed loop", file))
    return label, control


def check_diagnostics(label, diagnostic, *, replay=False):
    """Do not turn any compiler failure into permission to skip a proof."""
    actions = failures(diagnostic)
    imported = ([f"__codec_detect_{i}" for i in range(8)]
                + ["allocate::" + f for f in ("calloc", "free", "posix_memalign")]
                + ["crc32::pclmulqdq::checksum_" + f for f in ("copy", "finish", "fold")])
    symbols = Counter(f"error: a proved function uses `zlib_rs::{f}`, which is foreign and unsafe" for f in imported)
    missing = Counter({"error: no macro named `quickcheck` is in scope": 3,
                       "error: no macro named `offset_of` is in scope": 5})
    # Both configurations use the same native boundary once the
    # development calls have been resolved in the private test build.
    config = {label + ":zlib_rs": symbols, label + ":zlib_rs.tests": symbols if replay else missing}
    if set(actions) != set(config):
        raise ValueError(("unexpected checksum theorem", actions))
    for block in re.split(r"(?m)(?=^ERROR:)", diagnostic):
        errors = Counter(line for line in block.splitlines() if line.startswith("error:"))
        if not errors:
            continue
        header = re.search(r"^ERROR: .*Checking the theorem of (\S+) failed:", block)
        if not header or errors != config.pop(header[1], None) or sum(errors.values()) != actions[header[1]]["errors"]:
            raise ValueError("review changed checksum diagnostics", block[:1500])
    if config:
        raise ValueError(("missing checksum diagnostics", sorted(config)))
    return dict(imports=imported, test_macros={} if replay else dict(missing))


def runtime(root, name, source, deps, check):
    """Attempt ordinary library proofs first, without trusting host functions."""
    stamp = tree_hash(root)
    diagnostic = None
    for dependency in check:
        if dependency not in deps:
            raise ValueError("proof subject must be a direct dependency")
        proof = bazel(dependency, check=False)
        if tree_hash(root) != stamp:
            raise ValueError("client changed during proof")
        if proof.returncode:
            actions = (check_diagnostics(dependency, proof.stderr) if dependency.endswith("/zlib_rs")
                       else failures(proof.stderr))
            print(json.dumps(dict(library=dependency, verdict=False, failures=actions)), flush=True)
            diagnostic = dependency, proof.stderr
        else:
            print(json.dumps(dict(library=dependency, verdict=True)), flush=True)
    if diagnostic is None:
        raise ValueError("review newly available proofs and remaining imports before linking")
    label, stderr = diagnostic
    return trial(root, name, source, deps, stderr, stamp, checked=label, foreign=True)


def control_args(rustc, control, root):
    lib = root / "libzlib_rs.rlib"
    args = [rustc, "--target", TARGET, "-O", "-Ccodegen-units=1", "--edition=2021",
            "--crate-name=zlib_rs", "--crate-type=rlib", "--cap-lints=allow"]
    args += [f'--cfg=feature="{f}"' for f in FEATURES]
    subprocess.run([*args, control / "lib.rs", "-o", lib], check=True)
    return ["--extern", f"zlib_rs={lib}"]
