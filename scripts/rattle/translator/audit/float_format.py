"""Replay float formatting and check exact round trips without a host float parser."""
from decimal import Decimal
from hashlib import sha256
from itertools import zip_longest
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

import research
from native_release import compiler
from verified import TARGET, WORKSPACE, package, release_probe, tree_hash

REQUEST = "zmij@1.0.23"
SPECS = {32: (23, 8), 64: (52, 11)}


def samples(width):
    precision, exponent = SPECS[width]
    sign = 1 << (width - 1)
    high = 1 << (precision - 1)
    fractions = [0, 1, 2, 3, high-1, high, high+1, 2*high-3, 2*high-2, 2*high-1]
    for e in range(1 << exponent):
        for part in fractions:
            bits = (e << precision) | part
            yield bits
            yield sign | bits
    state = 0x54e5_4802_41da_b784
    for _ in range(32768):
        state = (state*6364136223846793005 + 1442695040888963407) % (1 << 64)
        yield state >> (64 - width)


def cases():
    return [(width, bits) for pair in zip_longest(samples(32), samples(64))
            for width, bits in zip((32, 64), pair) if bits is not None]


def round_trip(width, bits, token):
    """Test membership in the exact interval that rounds to this bit pattern."""
    precision, exponent = SPECS[width]
    sign = b"-" if bits >> (width - 1) else b""
    exp_mask = (1 << exponent) - 1
    e = (bits >> precision) & exp_mask
    fraction = bits & ((1 << precision) - 1)
    if e == exp_mask:
        return token == (b"NaN" if fraction else sign + b"inf")
    if not e and not fraction:
        return token == sign + b"0.0"
    if len(token) > 32 or not token.startswith(sign):
        return False
    text = token[len(sign):]
    if not re.fullmatch(rb"[0-9]+(?:\.[0-9]+)?(?:[Ee][+-]?[0-9]{1,3})?", text):
        return False
    num, den = Decimal(text.decode("ascii")).as_integer_ratio()
    significand = fraction + ((1 << precision) if e else 0)
    scale = max(e, 1) - (exp_mask >> 1) - precision
    # Work in quarter-ULPs. At a power of two above the smallest
    # normal, the preceding spacing is half the following spacing.
    scaled = num << (2 + max(-scale, 0))
    unit = den << max(scale, 0)
    middle = 4 * significand
    lower = (middle - (1 if e > 1 and not fraction else 2)) * unit
    upper = (middle + 2) * unit
    return lower < scaled < upper or (not (significand & 1) and scaled in (lower, upper))


def exercise(exe, records, expected=None):
    payload = b"".join(struct.pack("<BQ", w, bits) for w, bits in records)
    for _ in range(2):
        result = subprocess.run([exe], input=payload, capture_output=True, timeout=90)
        if result.returncode or result.stderr:
            raise ValueError((exe, result.returncode, result.stderr[:300]))
        lines = result.stdout.split(b"\n")
        if len(lines) != len(records)+1 or lines[-1]:
            raise ValueError(f"incorrect output framing from {exe}")
        if expected is None:
            for (width, bits), token in zip(records, lines):
                if not round_trip(width, bits, token):
                    raise ValueError(f"invalid round trip f{width} {bits:#x} {token!r}")
            expected = result.stdout
        elif expected != result.stdout:
            for (width, bits), old, new in zip(records, expected.split(b"\n"), lines):
                if old != new:
                    raise ValueError(f"changed formatting f{width} {bits:#x} {old!r} -> {new!r}")
            raise ValueError("changed output framing")
    return expected


def evidence(entry, folder):
    vector, = [edit for edit in entry["transformations"] if edit.get("rule") == "nominal vector types"]
    barriers, = [edit for edit in entry["transformations"] if edit.get("rule") == "identity register barrier"]
    defaults, = [edit for edit in entry["transformations"] if edit.get("rule") == "private integer defaults"]
    if vector != json.loads((folder / "vector-dependency.json").read_bytes()):
        raise ValueError("SIMD dependency differs from the report")
    package(vector["library"], "rt_simd")
    expected_ops = dict(add_epi64=1, cmpgt_epi8=1, cvtsi128_si64=1, load_si128=7, movemask_epi8=1,
                        mul_epu32=2, mulhi_epu16=2, mullo_epi16=2, or_si128=2, setzero_si128=1,
                        shuffle_epi32=1, slli_epi16=1, slli_epi32=1, srli_epi16=1, srli_epi64=1, sub_epi16=2)
    expected_controls = dict(shuffle_epi32=27, slli_epi16=8, slli_epi32=16, srli_epi16=3, srli_epi64=40)
    for mode in ("library", "test"):
        ops = vector["operations"]
        if (ops[mode] != {"_mm_" + k: v for k, v in expected_ops.items()}
                or ops["controls"][mode] != {"_mm_" + k: [v] for k, v in expected_controls.items()}):
            raise ValueError("review x86 formatting operations")
    sites, = barriers["sites"]
    if [c["type"] for c in sites["calls"]] != ["*const u64", "*const Data", "i32", "*const Data"]:
        raise ValueError("unexpected register barriers")
    text = (folder / "src/lib.rs").read_text()
    if (text.count("::core::hint::black_box(") != 4
            or "_mm_srli_epi64::<{DIV10K_EXP}>" not in text
            or "_mm_shuffle_epi32::<{_MM_SHUFFLE(0, 1, 2, 3)}>" not in text):
        raise ValueError("lost an optimization barrier or computed SIMD control")
    values = {}
    for row in defaults["sites"]:
        a, b = row["instances"]
        if not (a["inherited"] and b["inherited"] and row["type"] == "i32"):
            raise ValueError("changed formatter default")
        pair = {x["type"]: int(x["value_bits"]) for x in (a, b)}
        values[row["constant"]] = [pair["f32"], pair["f64"]]
    expected = dict(NUM_SIG_BITS=[23, 52], NUM_EXP_BITS=[8, 11], EXP_MASK=[255, 2047],
                    EXP_BIAS=[127, 1023], EXP_OFFSET=[150, 1075])
    if (values != {"::FloatTraits::" + k: v for k, v in expected.items()} or len(defaults["sites"]) != 5):
        raise ValueError("unexpected exponent constants")
    return vector["library"], values


def inputs(run):
    manifest, read = release_probe(run, REQUEST)
    plan = read("plan.json")
    cargo = read("cargo-units.json")
    root, = cargo["roots"]
    units = cargo["units"]
    unit = units[root]
    entry = plan["packages"]["zmij"]
    if (manifest["status"] != "succeeded" or plan["target"] != TARGET or plan["roots"] != ["zmij"]
            or read("probes.json") != {"zmij": {"stage": "passed MIR"}}
            or set(plan["packages"]) != {"zmij"} or not entry["eligible"] or entry["dependencies"]
            or plan["source_forms"]["root_counts"] != {"rust_rs": 1}
            or plan["source_forms"]["module_counts"]
            or plan["source_forms"]["support_root_counts"] != {"native_rt": 1}
            or sorted((u["mode"], u["target"]["name"]) for u in units) != [
                ("build", "build-script-build"), ("build", "zmij"), ("run-custom-build", "build-script-build")]
            or unit["pkg_id"] != entry["package_id"] or not unit["pkg_id"].endswith("#"+REQUEST)
            or unit["platform"] != TARGET or unit["profile"] != entry["cargo_profile"]
            or unit["profile"]["name"] != "release" or entry["features"] or unit["features"]
            or entry["build_script"] != {"cfgs": [], "env_keys": []}
            or entry["target_features"] != [f'target_feature="{f}"' for f in ("fxsr", "sse", "sse2")]):
        raise ValueError("review floating-point formatter release profile")
    original = Path(unit["target"]["src_path"]).parent
    expected = dict(zmij=dict(features=[], package_id=unit["pkg_id"], original_sha256=tree_hash(original)))
    label = entry["label"]
    lib, values = evidence(entry, package(label, "zmij"))
    return expected, label, lib, values, Path(__file__).with_suffix(".rs.in").read_bytes()


def main(run):
    cpus = [line.split() for line in Path("/proc/cpuinfo").read_text().splitlines()
            if line.startswith("flags")]
    if not cpus or not all("avx2" in cpu for cpu in cpus):
        raise RuntimeError("requires AVX2")
    snapshot = inputs(run)
    expected, label, lib, values, src = snapshot
    records = cases()
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="formats_") as client):
        rust = Path(tmp) / "reference"
        flags = compiler([REQUEST], ["zmij"], expected=expected)
        subprocess.run([*flags, "--crate-name", "float_format", "-", "-o", rust], input=src, check=True)
        output = exercise(rust, records)
        exe, verdict = research.check_dependency_first(Path(client), label, "float_format", src, [label])
        exercise(exe, records, output)
    if inputs(run) != snapshot:
        raise ValueError("changed formatter input")
    counts = {f"f{w}": sum(width == w for width, _ in records) for w in SPECS}
    print(json.dumps(dict(run=run.name, label=label, simd=lib, constants=values, cases=counts,
                          client_sha256=sha256(src).hexdigest(), output_sha256=sha256(output).hexdigest(),
                          repetitions=2, execution="verdict" if verdict else "UNPROVED")))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
