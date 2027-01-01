"""Verify the actual zlib-rs combine function and compare it with locked Cargo."""
from hashlib import sha256
from itertools import product
from pathlib import Path
from random import Random
from struct import pack, unpack_from
import subprocess
import tempfile
import zlib

from native_release import artifacts
from research import bazel, failures
from verified import WORKSPACE, tree_hash

CASE = Path(__file__).with_suffix("")
REQUEST = "zlib-rs@0.6.9"
FEATURES = ["rust-allocator", "std"]
SOURCE = "d86137e9b07e144d8f4e995f4945be6c290bef919239aaac1e9ea07aff69b011"
PACKAGE = "registry+https://github.com/rust-lang/crates.io-index#" + REQUEST
EXPECTED = {"zlib_rs": dict(features=FEATURES, package_id=PACKAGE, original_sha256=SOURCE)}
BASE = 65521


def source():
    args, selected = artifacts([REQUEST], ["zlib_rs"], expected=EXPECTED)
    unit = selected["zlib_rs"]
    if (unit["target"]["edition"] != "2021" or unit["profile"]["opt_level"] != "3"
            or unit["profile"]["debug_assertions"] or unit["profile"]["overflow_checks"]):
        raise ValueError("review the zlib-rs release configuration")
    return args, Path(unit["target"]["src_path"]).parent


def contract():
    return (CASE / "contract.rt.in").read_text()


def contracted(src):
    # Only declarations from the digest-checked dependency. Keep self::BASE.
    text = (src / "adler32.rs").read_text()
    start = "pub fn adler32_combine(adler1: u32, adler2: u32, len2: u64) -> u32"
    base, = (line for line in text.splitlines() if line.startswith("const BASE:"))
    if text.count(start + " {") != 1:
        raise ValueError("review the combine signature")
    body = text[text.index(start) + len(start) + 1:]
    return f"#![dialect(Rust)]\n{base}\n#[total]\n{start}\n{contract()}" + body[:body.index("\n}") + 2] + "\n"


def combined(first, second, n):
    """Normal residues for checksums, bounded reductions for arbitrary u32 arguments."""
    hi1, lo1 = divmod(first, 1 << 16)
    hi2, lo2 = divmod(second, 1 << 16)
    if max(hi1, hi2, lo1, lo2) < BASE:
        return ((hi1 + hi2 + n * (lo1 - 1)) % BASE) * 65536 + (lo1 + lo2 - 1) % BASE

    def reduced(value, limit):
        q, r = divmod(value, BASE)
        return r + max(q - limit, 0) * BASE

    lo = reduced(lo1 + lo2 + BASE - 1, 2)
    hi = reduced((lo1 * n) % BASE + hi1 + hi2 + BASE - n % BASE, 3)
    # A residual bit 16 of lo overlaps bit 0 of hi. Do not mask lo
    # separately, or use addition to pack the two components.
    return lo | ((hi & 65535) << 16)


def cases():
    lengths = (0, 1, 15, 32, 5552, BASE - 1, BASE, BASE + 1, 262144, 2**32, 2**64 - 1)
    components = (0, 1, BASE - 2, BASE - 1, BASE, BASE + 1, 65528, 65529, 65534, 65535)
    halves = [a + (b << 16) for a, b in product(components, repeat=2)]
    for x, y, n in product(halves, halves, lengths):
        yield x, y, n, combined(x, y, n)
    rng = Random(314159)
    for n in (0, 1, 31, 32, 33, 5551, 5552, BASE, 262143, 262144, 262145):
        data = rng.randbytes(n)
        for i in sorted({0, n // 3, n // 2, n}):
            yield zlib.adler32(data[:i]), zlib.adler32(data[i:]), n - i, zlib.adler32(data)
    for _ in range(4096):
        a, b, n = rng.getrandbits(32), rng.getrandbits(32), rng.getrandbits(64)
        yield a, b, n, combined(a, b, n)


def exercise(root, rust, checked):
    samples = list(cases())
    data = b"".join(pack("<IIQ", a, b, n) for a, b, n, _ in samples)
    reference = None
    for program in (rust, checked, checked, rust):
        with tempfile.TemporaryDirectory(dir=root) as tmp:
            (Path(tmp) / "requests.bin").write_bytes(data)
            run = subprocess.run([program], cwd=tmp, capture_output=True, timeout=30, check=True)
            answer = (Path(tmp) / "answers.bin").read_bytes()
            if (run.stdout or run.stderr or len(answer) != 4 * len(samples)
                    or (Path(tmp) / "requests.bin").read_bytes() != data):
                raise ValueError("bad combine transcript")
        if reference is None:
            for i, (_, _, _, expected) in enumerate(samples):
                if unpack_from("<I", answer, 4 * i)[0] != expected:
                    raise ValueError(("wrong combine", i))
            reference = answer
        elif answer != reference:
            raise ValueError("combine differs from Cargo")
    print(len(samples), "cases twice, sha256", sha256(reference).hexdigest())


def run(root):
    args, src = source()
    client = (CASE / "client.rs").read_text()
    rust = root / "reference"
    subprocess.run([*args, "-", "-o", rust], text=True, input=client, check=True)
    lib = root / "combine"
    app = root / "client"
    for folder in (lib / "src", lib / "proofs", app / "src"):
        folder.mkdir(parents=True)
    (lib / "proofs/Lib.antt").write_bytes((CASE / "Lib.antt").read_bytes())
    original = contracted(src)
    path = lib / "src/lib.rt"
    path.write_text(original)
    (lib / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_library")\n'
        'rattle_library(name="combine", crate_edition="2021", const_eval=True, debug_assertions=False, '
        'deps=["//library/std"], visibility=["//visibility:public"])\n')
    (app / "src/main.rs").write_text(client.replace("zlib_rs::adler32::", "combine::"))
    (app / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_binary")\n'
        'rattle_binary(name="client", crate_edition="2024", debug_assertions=False, o3=True, fallback=False, '
        f'proved=True, deps=["//library/std","//{root.name}/combine"])\n')
    label = f"//{root.name}/client"
    out = WORKSPACE / "bazel-bin" / root.name / "client/client"
    stamp = tree_hash(root)

    def strict():
        build = bazel(label, check=False)
        if (build.returncode or not out.with_suffix(".verdict").is_file()
                or out.with_suffix(".unproved").exists() or tree_hash(root) != stamp
                or out.read_bytes() != out.with_suffix(".verdict").read_bytes()):
            raise RuntimeError(build.stderr)
        return sha256(out.read_bytes()).hexdigest()

    before = strict()
    for old, new, symptoms in [
        ("sum2 << 16", "sum2 << 15", ("grind (pack ", "grind (low, high)")),
        ("(sum1 | (sum2 << 16))", "((sum1 % BASE) | (sum2 << 16))", ("grind (low, high)",)),
    ]:
        if original.count(old) != 1:
            raise ValueError(("ambiguous source", old))
        try:
            path.write_text(original.replace(old, new))
            wrong = bazel(label, check=False)
        finally:
            path.write_text(original)
        action = f"//{root.name}/combine:combine"
        expected = {action: dict(test_configuration=False, unresolved_names=[], errors=len(symptoms))}
        if (not wrong.returncode or failures(wrong.stderr) != expected or "compiler bug:" in wrong.stderr
                or any(key not in wrong.stderr for key in symptoms)):
            raise RuntimeError("expected a return proof failure\n" + wrong.stderr[-2400:])
        print("proof rejected", new, flush=True)
    if strict() != before or tree_hash(src) != SOURCE:
        raise ValueError("restoring the proof changed the executable or inputs")
    exercise(root, rust, out)
    print("strict combine verdict, restored", before)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="adler_", dir=WORKSPACE) as folder:
        run(Path(folder))
