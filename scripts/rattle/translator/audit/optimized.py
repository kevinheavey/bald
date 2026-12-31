"""Keep real runtime-dispatched fast paths through a generated native adapter."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import os
import re
import subprocess
import tempfile
import zlib

from bridge import prepare, verify
from measure import digest, measure
from native_release import build
from verified import ROOT, WORKSPACE, tree_hash

CASE = ROOT / "audit/optimized"
PACKAGES = ["bald-byte-search", "bald-input-name", "bald-output-bytes", "bald-output-digest", "bald-pdb-model",
            "bald-output-gdb-hash", "bald-sha256"]
LIBRARIES = [u.replace("-", "_") for u in PACKAGES] + ["crc32fast", "bald_x86_features", "fearless_simd"]


def release():
    return build(PACKAGES, LIBRARIES)


def controls(work, args):
    driver = (CASE / "main.rt").read_text()
    # One direct Rust control. The second uses both halves of the actual
    # generated bridge and the very same shared object as the Rattle client.
    for name, file in (("direct", CASE / "bridge.rs"), ("shim", work / "bridge.rs")):
        flags = [] if name == "direct" else ["-L", f"native={work}", "-Clink-arg=-Wl,-rpath,$ORIGIN"]
        src = work / (name + ".rs")
        src.write_text(file.read_text() + "\n" + driver)
        subprocess.run([*args, *flags, src, "-o", work / name], cwd=work, check=True)
    # Only a correctness control. Never substitute this code for an optimized
    # function in a measured binary or the host used by a Rattle client.
    control = (CASE / "bridge.rs").read_text()
    call = "bald_output_digest::digest_chunk_partial(index, bytes)"
    if control.count(call) != 1:
        raise ValueError("recheck the independent scalar comparison")
    control = control.replace(call, "bald_output_digest::digest_chunk_scalar(index, bytes)")
    (work / "scalar.rs").write_text(control + "\n" + driver)
    subprocess.run([*args, "scalar.rs", "-o", "scalar"], cwd=work, check=True)


INSTRUCTIONS = {
    "bald_input_name::nul_len_sse2": [r"pcmpeqb\s+xmm", r"pmovmskb\s+\w+,xmm"],
    "bald_input_name::nul_len_avx2": [r"vpcmpeqb\s+ymm", r"vpmovmskb\s+\w+,ymm",
                                      r"vpcmpeqb\s+xmm", r"vpmovmskb\s+\w+,xmm"],
    "bald_output_digest::digest_chunk_aes": [r"\baesenc\s+xmm"],
    "bald_output_gdb_hash::avx2::hash::__fearless_simd_kernel": [r"\bvpmulld\s+ymm"],
    "bald_sha256::sha256_shani": [r"\bsha256rnds2\s+xmm"],
    "bald_output_digest::digest_x86::digest_chunk_vaes": [r"\bvaesenc\s+ymm"],
    "bald_output_bytes::streaming::copy": [r"vmovnt\w+\s+zmmword", r"\bsfence\b"],
    "crc32fast::specialized::pclmulqdq::calculate": [r"\bpclmul\w+\s+xmm"],
    "crc32fast::specialized::pclmulqdq::calculate_avx2": [r"\bvpclmul\w+\s+ymm"],
    "crc32fast::specialized::pclmulqdq::calculate_avx512": [r"\bvpclmul\w+\s+zmm"],
}


def check_instructions(bodies, required):
    selected = {}
    for name, checks in required.items():
        body = bodies[name]
        counts = [len(re.findall(pattern, body, re.I)) for pattern in checks]
        if not all(counts):
            raise ValueError(("lost optimized instruction", name, checks, counts))
        selected[name] = counts
    if re.search(r"\b[yz]mm\d+|\bv[a-z]+\s", bodies["bald_input_name::nul_len_sse2"]):
        raise ValueError("wide vector instruction in baseline path")
    return selected


def instructions(host):
    code = subprocess.check_output(["objdump", "-dC", "-M", "intel", "--no-show-raw-insn", host], text=True)
    bodies = dict(re.findall(r"^[a-f0-9]+ <([^\n]+)>:\n(.*?)(?=\n\n)", code, re.M | re.S))
    selected = check_instructions(bodies, INSTRUCTIONS)
    search = next(body for name, body in bodies.items() if re.fullmatch("__bald_bridge_[0-9a-f]+_0", name))
    route = next(body for name, body in bodies.items() if re.fullmatch("__bald_bridge_[0-9a-f]+_2", name))
    if ("memchr" not in search or len(re.findall(r"QWORD PTR \[rdi", route)) < 3
            or len(re.findall(r"\brol\s", route)) < 2 or "imul" not in route):
        raise ValueError("re-check glibc search or sampled name routing")
    return selected


def environment(narrow=False):
    env = {k: v for k, v in os.environ.items() if k not in ("LD_PRELOAD", "LD_LIBRARY_PATH", "GLIBC_TUNABLES")}
    if narrow:
        env["GLIBC_TUNABLES"] = "glibc.cpu.hwcaps=-AVX2"
    return env


def run_program(path, args=(), *, narrow=False):
    result = subprocess.run([path, *args], env=environment(narrow), capture_output=True, timeout=90)
    if result.returncode or result.stderr or not result.stdout:
        raise ValueError((path, args, result.returncode, result.stderr[:1024]))
    return result.stdout


def oracle(out):
    first, *rows, end = out.decode().splitlines()
    if not first.startswith("features ") or end != "copy ok":
        raise ValueError("incomplete run")
    features = int(first.split()[1])
    expected = [0,1,2,3,4,7,8,9,15,16,17,19,20,21,23,27,31,32,33,63,64,65,95,96,97,127,128,129,255,256,257,
                511,512,513,1023,1024,1025,4095,4096,4097]
    if len(rows) != 64 * len(expected):
        raise ValueError("missing alignments and lengths")
    data = bytes(1 + ((i * 43 + i // 131 + 53) % 251) for i in range(max(expected) + 64))
    partials = bytearray()
    for ordinal, line in enumerate(rows):
        start, n, _name, crc, pdb, found, symbol, *words = map(int, line.split())
        if (start, n) != (ordinal // len(expected), expected[ordinal % len(expected)]) or len(words) != 20:
            raise ValueError("wrong case or digest length")
        span = data[start:start+n]
        index = span.find(bytes([1+(start*7+n)%251]))
        if (zlib.crc32(span) != crc or zlib.crc32(span, 0xffffffff) ^ 0xffffffff != pdb
                or found != (n if index == -1 else index)):
            raise ValueError(("incorrect CRC or byte index", start, n))
        # GDB's documented serial recurrence, independent of the SIMD folds.
        reference = 0
        for ch in span.lower():
            reference = (reference * 67 + ch - 113) & 0xffffffff
        if reference != symbol or sha256(span).digest() != b"".join(w.to_bytes(8, "little") for w in words[:4]):
            raise ValueError(("incorrect GDB symbol or standard digest", start, n))
        for word in words[4:]:
            partials.extend(word.to_bytes(8, "little"))
    return features, bytes(partials)


def validate(work, paths):
    print("instruction inventory", json.dumps(instructions(work / "libhost.so")), flush=True)
    outputs = []
    masks = []
    for narrow in (False, True):
        table = {k: run_program(path, narrow=narrow) for k, path in {**paths, "scalar": work / "scalar"}.items()}
        if len(set(table.values())) != 1:
            raise ValueError("different input, hardware or output rows")
        result = table["direct"]
        features, chunks = oracle(result)
        masks.append(features)
        outputs.append(result.split(b"\n",1)[1])
        print("AVX2 masked" if narrow else "normal", "feature mask", features,
              "2560 byte ranges", len(chunks), "digest bytes and 180 copies each", flush=True)
    if masks[1] & 5 or outputs[0] != outputs[1]:
        raise ValueError(("dispatch restriction failed", masks))
    for bit, branch in enumerate(["NUL AVX2", "AES", "VAES", "AVX512F", "PCLMULQDQ", "SHA-NI", "POPCNT",
                                  "fearless AVX2"]):
        if not masks[0] & (1 << bit):
            print("hardware path unavailable:", branch, flush=True)
    return masks


def timing(work, programs):
    for name, op, size, count in [
        ("memchr",0,96,2000000), ("nul",1,96,2000000), ("route",2,96,2000000),
        ("crc",3,16384,20000), ("pdb",7,19,1000000), ("pdb",7,16384,20000),
        ("gdb",8,96,1000000), ("sha256",9,16384,2000),
        ("digest",4,16384,20000), ("copy",5,4096,500000), ("stream",6,4194367,96),
    ]:
        args = [str(x) for x in (op,size,count)]
        print("benchmark",name,size,count,flush=True)
        measure(programs, run_program(programs["direct"], args), args=args, env=environment())


def run(work, benchmark):
    snapshot = tree_hash(CASE)
    artifacts = release()
    header = prepare(CASE, work, artifacts)
    (work / "src").mkdir()
    (work / "src/main.rt").write_text(header + (CASE / "main.rt").read_text())
    checked = verify(work, "optimized")
    controls(work, artifacts[0])
    programs = {"direct":work / "direct","shim":work / "shim","rattle":checked}
    before = digest(work / "libhost.so")
    validate(work, programs)
    if benchmark:
        timing(work, programs)
    if snapshot != tree_hash(CASE) or digest(work / "libhost.so") != before:
        raise ValueError("changed benchmark inputs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bench",action="store_true")
    with tempfile.TemporaryDirectory(dir=WORKSPACE,prefix="optimized_") as name:
        run(Path(name),parser.parse_args().bench)
