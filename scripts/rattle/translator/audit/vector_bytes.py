"""Compare the generated x86 byte operations with Rust and a scalar oracle."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from research import binary
from vector_bits import dependency
from vector_ops import prove, rust_dialect_copy
from verified import TARGET, WORKSPACE, tree_hash

EXPECTED = b"256 256 512 458624133\n"


def program():
    template = Path(__file__).with_suffix(".rs.in").read_text()
    extracts = []
    for prefix, vector, lanes in [("_mm", "x", 16), ("_mm256", "xx", 32)]:
        for i in range(lanes):
            extracts.append(
                f"assert_eq!({prefix}_extract_epi8::<{i}>({vector}), a[{i}] as i32);")
    for i in range(4):
        values = ", ".join(f"a[{8*i+j}]" for j in range(8))
        extracts.append(f"assert_eq!(_mm256_extract_epi64::<{i}>(xx), i64::from_le_bytes([{values}]));")
    controls = [f"{i} => controls::<{i}>(x, y, p)," for i in range(256)]
    return (template.replace("@extracts@", "\n        ".join(extracts))
            .replace("@controls@", "\n            ".join(controls)))


def check_operations(bits, body):
    """Check all occurrences, including unrolled and tail copies."""
    if bits not in (128, 256):
        raise ValueError("invalid register width")
    required = {"vpshufb", "vpalignr", "vpsrlw"}
    if bits == 256:
        required.update(("vpunpcklbw", "vpunpckhbw"))
    # Rattle places constants after the cold panic path. Disassembling
    # those bytes as instructions would give misleading operation counts.
    body = re.split(r"^[ \t]*[0-9a-f]+:[ \t]+ud2\b", body, maxsplit=1, flags=re.M)[0]
    counts = Counter()
    for op, operands in re.findall(r"^[ \t]*[0-9a-f]+:[ \t]+(v\w+)[ \t]+([^\n]*)$", body, re.M):
        width = "ymm" if "%ymm" in operands else "xmm" if "%xmm" in operands else ""
        if op in required and width != ("ymm" if bits == 256 else "xmm"):
            raise ValueError(f"wrong vector width for {op}: {operands}")
        if width:
            counts[f"{op}.{width}"] += 1
    key = "ymm" if bits == 256 else "xmm"
    if not all(counts[f"{name}.{key}"] for name in required):
        raise ValueError(f"missing hot path operation in {bits} bits: {counts}")
    return dict(sorted(counts.items()))


def inspect(exe):
    names = [row.split()[-1] for row in subprocess.check_output(["nm", "-S", exe], text=True).splitlines()
             if re.fullmatch(r"\w+ \w+ [tT] \S+", row)]
    result = {}
    for bits in (128, 256):
        symbol, = [name for name in names if name.endswith((f"::move{bits}", f"7move{bits}"))]
        body = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn",
                                        f"--disassemble={symbol}", exe], text=True)
        result[symbol] = check_operations(bits, body)
    return result


def code_hashes(text, base, symbols):
    """Include inline constants, relocations and padding within each symbol."""
    found = {}
    for row in symbols.splitlines():
        m = re.fullmatch(r"([0-9a-f]+) ([0-9a-f]+) [tT] byte_ops::"
                         r"(controls#[0-9a-f]+|move128|move256|extracts)", row)
        if m:
            start, size = int(m[1], 16) - base, int(m[2], 16)
            if start < 0 or size == 0 or start + size > len(text) or m[3] in found:
                raise ValueError(f"invalid code extent {row}")
            found[m[3]] = (size, sha256(text[start:start + size]).hexdigest())
    if len(found) != 259 or not {"move128", "move256", "extracts"} <= found.keys():
        raise ValueError("expected 256 specialized controls and three other kernels")
    return found


def kernels(exe):
    headers = subprocess.check_output(["objdump", "-h", exe], text=True)
    row, = [line.split() for line in headers.splitlines() if line.split()[1:2] == [".text"]]
    size, base, _, offset = [int(k, 16) for k in row[2:6]]
    text = exe.read_bytes()[offset:offset + size]
    symbols = subprocess.check_output(["nm", "-S", exe], text=True)
    return code_hashes(text, base, symbols)


def measurements(name, exe):
    for _ in range(2):
        observed = subprocess.run([exe], capture_output=True, check=True, timeout=60)
        if observed.stdout != EXPECTED or observed.stderr:
            raise ValueError(f"unexpected {name} result {observed.stdout!r} {observed.stderr[:120]!r}")
    return inspect(exe)


def variant(label, client, name, headers):
    # Equal length paths avoid changing the sizes of diagnostic strings.
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="byte_ops_") as folder:
        stage = Path(folder)
        selected, original = rust_dialect_copy(stage, label, headers) if headers else (label, None)
        prove(selected)
        exe, verdict = binary(stage, "byte_ops", client, [selected])
        stamp = tree_hash(stage)
        instructions = measurements(name, exe)
        code = kernels(exe)
        if tree_hash(stage) != stamp or (headers and tree_hash(stage / "rt_simd") != original):
            raise ValueError("changed SIMD inputs")
        report = dict(library_theorem=True, client_verdict=verdict, instructions=instructions,
                      bytes={k: v[0] for k, v in code.items() if not k.startswith("controls#")},
                      controls_bytes=sum(v[0] for k, v in code.items() if k.startswith("controls#")),
                      kernel_digest=sha256(json.dumps(code, sort_keys=True).encode()).hexdigest())
        return report, code


def compare(a, b):
    if a.keys() != b.keys():
        raise ValueError("mismatched SIMD specialization identities")
    return dict(identical_bytes=sum(a[k] == b[k] for k in a),
                shorter=sum(a[k][0] < b[k][0] for k in a),
                same_size=sum(a[k][0] == b[k][0] for k in a),
                longer=sum(a[k][0] > b[k][0] for k in a))


def main(run):
    flags = [line.split() for line in Path("/proc/cpuinfo").read_text().splitlines()
             if line.startswith("flags")]
    if not flags or not all("avx2" in row and "ssse3" in row for row in flags):
        raise RuntimeError("requires AVX2 and SSSE3")
    label, _ = dependency(run)
    body = program()
    with tempfile.TemporaryDirectory() as tmp:
        reference = Path(tmp) / "reference"
        source = reference.with_suffix(".rs")
        source.write_text("use core::arch::x86_64::*;\n" + body)
        subprocess.run(["rustc", "--edition=2024", "--target", TARGET, "-Ctarget-feature=+avx2",
                        "-O", source, "-o", reference], check=True)
        rust = measurements("rust", reference)
    client = ("use rt_simd::x86_64::*;\n" + body).encode()
    variants, code = {}, {}
    for name, headers in (("native", set()), ("rust_dialect", {"lib.rt", "access.rt"}),
                          ("lib_only", {"lib.rt"}), ("access_only", {"access.rt"})):
        variants[name], code[name] = variant(label, client, name, headers)
    if label != dependency(run)[0]:
        raise ValueError("changed SIMD library")
    comparisons = {a + "_vs_" + b: compare(code[a], code[b]) for a, b in [
        ("native", "rust_dialect"), ("native", "access_only"), ("rust_dialect", "lib_only")]}
    print(json.dumps(dict(label=label, body=sha256(body.encode()).hexdigest(), rust=rust,
                          variants=variants, comparisons=comparisons,
                          samples=256, controls=256, repetitions=2,
                          byte_lanes_per_sample=512, extracted_lanes_per_sample=52,
                          checksum=int(EXPECTED.split()[-1]))))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
