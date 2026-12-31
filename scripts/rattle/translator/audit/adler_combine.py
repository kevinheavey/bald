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
from research import bazel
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


def contracted(src):
    # Only declarations from the digest-checked dependency. Keep self::BASE.
    text = (src / "adler32.rs").read_text()
    start = "pub fn adler32_combine(adler1: u32, adler2: u32, len2: u64) -> u32"
    base, = (line for line in text.splitlines() if line.startswith("const BASE:"))
    if text.count(start + " {") != 1:
        raise ValueError("review the combine signature")
    body = text[text.index(start) + len(start) + 1:]
    contract = (CASE / "contract.rt.in").read_text()
    return f"#![dialect(Rust)]\n{base}\n#[total]\n{start}\n{contract}" + body[:body.index("\n}") + 2] + "\n"


def cases():
    lengths = (0, 1, 15, 32, 5552, BASE - 1, BASE, BASE + 1, 262144, 2**32, 2**64 - 1)
    components = (0, 1, BASE - 2, BASE - 1)
    for a, b, c, d, n in product(components, components, components, components, lengths):
        yield a + (b << 16), c + (d << 16), n, (a + c - 1) % BASE + (((b + d + n * (a - 1)) % BASE) << 16)
    rng = Random(314159)
    for n in (0, 1, 31, 32, 33, 5551, 5552, BASE, 262143, 262144, 262145):
        data = rng.randbytes(n)
        for i in sorted({0, n // 3, n // 2, n}):
            yield zlib.adler32(data[:i]), zlib.adler32(data[i:]), n - i, zlib.adler32(data)
    # Noncanonical arguments have no modular postcondition. Still require
    # agreement with Rust for them, including noncanonical upper halves.
    for _ in range(4096):
        yield rng.getrandbits(32), rng.getrandbits(32), rng.getrandbits(64), None
    yield 0xffffffff, 0xffffffff, 0xffffffffffffffff, None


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
                if expected is not None and unpack_from("<I", answer, 4 * i)[0] != expected:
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
                or out.with_suffix(".unproved").exists() or tree_hash(root) != stamp):
            raise RuntimeError(build.stderr)
        return sha256(out.read_bytes()).hexdigest()

    before = strict()
    path.write_text(original.replace("sum2 << 16", "sum2 << 15"))
    wrong = bazel(label, check=False)
    if (not wrong.returncode or "error: `omega`: the goal does not follow" not in wrong.stderr
            or "combine/proofs/Lib.antt:" not in wrong.stderr or "omega (pack " not in wrong.stderr
            or "* 2 ^ 15" not in wrong.stderr or "found 1 error" not in wrong.stderr):
        raise RuntimeError("expected a return proof failure\n" + wrong.stderr[-2400:])
    path.write_text(original)
    if strict() != before or tree_hash(src) != SOURCE:
        raise ValueError("restoring the proof changed the executable or inputs")
    exercise(root, rust, out)
    print("strict combine verdict, wrong shift rejected, restored", before)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="adler_", dir=WORKSPACE) as folder:
        run(Path(folder))
