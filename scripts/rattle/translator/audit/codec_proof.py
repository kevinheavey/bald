"""Strict proofs for the scalar checksum, encoder arithmetic and frame boundaries."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

import adler_combine
import codec_samples
import shard_release
from measure import digest
from research import bazel, failures
from shard_release import REPO, FILES
from verified import WORKSPACE, tree_hash

ROOT = Path(__file__).with_suffix("")
SUMS = "result ≡ (specs.second adler sum2 buf.now % 65521) * 65536 + specs.first adler buf.now % 65521"
CONTRACTS = {
    "adler32_len_1": """    requires { 0 < length buf.now × adler < 65536 × sum2 < 65536 }
    ensures {
        (b : ℕ) → basics.slice.HasAt buf.now 0 b →
        result ≡ ((sum2 + adler + b) % 65521) * 65536 + (adler + b) % 65521
    }""",
    "adler32_len_16": """    requires { length buf.now < 16 × adler ≤ 1477215 × sum2 ≤ 4271103375 }
    ensures { """ + SUMS + " }",
    "adler32_len_64": """    requires { length buf.now < 5552 × adler < 65536 × sum2 < 65536 }
    ensures { """ + SUMS + " }",
    "adler32_rust": """    ensures empty { length buf.now ≡ 0 → result ≡ adler }
    ensures sums {
        0 < length buf.now →
        result ≡ (specs.second (adler % 65536) (adler / 65536) buf.now % 65521) * 65536
            + specs.first (adler % 65536) buf.now % 65521
    }""",
    "adler32_combine": adler_combine.contract().replace("adler1", "first").replace(
        "adler2", "second").replace("len2", "second_len").rstrip(),
    "zlib_header": """    ensures {
        result ≡ (120 ∷ cond (ltb level 2) 1 (cond (ltb level 6) 94 (cond (ltb level 7) 156 218)) ∷ [])
    }""",
    "zstd_frame_len": """    ensures bounds {
        (n : ℕ) → result ≡ Some n → 13 ≤ n × n ≤ length stream.now
            × take 6 stream.now ≡ (40 ∷ 181 ∷ 47 ∷ 253 ∷ 4 ∷ 56 ∷ [])
    }
    ensures exact { (n : ℕ) → (result ≡ Some n) ↔ specs.Frame stream.now n }""",
    "split": """    ensures accepted {
        (parts : _) → result ≡ Some parts →
            length parts ≡ (size + 262143) / 262144 × specs.Pieces stream.now parts
            × specs.Complete ((size + 262143) / 262144) stream.now
    }
    ensures rejected { result ≡ None → specs.Complete ((size + 262143) / 262144) stream.now → ⊥ }""",
    "shard_output_size": """    ensures {
        basics.slice.Gets (4194304 ≤ size × size ≤ 4294967296 × min_workers ≤ workers × size ≤ compressed * 8)
            (λ n. n ≡ size) result
    }""",
}


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(("ambiguous source", old))
    return text.replace(old, new)


def extract(text, name):
    key = f"\nfn {name}("
    if text.count(key) != 1:
        raise ValueError(("ambiguous function", name))
    start = text.index(key) + 1
    return "pub " + text[start:text.index("\n}", start) + 2] + "\n"


def annotate(text):
    for name, spec in CONTRACTS.items():
        pattern = rf"^((?:pub(?:\(crate\))? )?fn {name}\(.*) {{$"
        for sig in re.findall(pattern, text, flags=re.MULTILINE):
            text = once(text, sig + " {", f"#[total]\n{sig}\n{spec}\n{{")
    return text


def partition(source):
    """The exact frame list between the size/worker gate and the parallel decoders."""
    shard, = (s for s in source.splitlines() if s.startswith("const SHARD:"))
    decode = extract(source, "sharded_zstd")
    body = decode[decode.index("    let count = size.div_ceil(SHARD);"):decode.index("    let mut out =")]
    return (shard + "\npub fn split(size: usize, mut stream: &[u8]) -> Option<Vec<&[u8]>> {\n"
            + body + "    Some(frames)\n}\n")


def libraries(src):
    """Preserve bodies, including unchecked accesses and both unrolling branches."""
    def bald(crate):
        p = REPO / "crates" / f"bald-{crate}" / "src/lib.rs"
        if digest(p) != FILES[crate]:
            raise ValueError(("review compressed input sources", p))
        return p.read_text()

    generic = (src / "adler32/generic.rs").read_text()
    constants = (src / "adler32.rs").read_text()
    base = "\n".join(s for s in constants.splitlines() if s.startswith(("const BASE:", "const NMAX:")))
    if len(base.splitlines()) != 2:
        raise ValueError("missing Adler bounds")
    adler = once(generic, "use super::{BASE, NMAX};", base)
    encode = bald("debug-compress")
    encproof = extract(encode, "zlib_header") + extract(encode, "adler32_combine")
    decode = bald("input-decompress")
    header, = (s for s in decode.splitlines() if s.startswith("const ZSTD_SHARD_HEADER:"))
    gate = extract(decode, "shard_output_size")
    # Model the thread query by an explicit argument. The shard audit
    # separately observes actual pool widths and scheduling decisions.
    gate = once(gate, "min_workers: usize)", "min_workers: usize, workers: usize)")
    gate = once(gate, "rayon::current_num_threads()", "workers")
    scanframe = header + "\n" + extract(decode, "zstd_frame_len") + gate + partition(decode)
    return dict(adler=adler, encproof=encproof, scanframe=scanframe)


def stage(root, sources):
    client = (ROOT / "client.rs").read_text()
    preamble = {
        "adler": "ghost { use Rattle.core.specs as basics };\n",
        "encproof": '#![dialect(Rust)]\n#![targets("x86_64-linux")]\n',
        "scanframe": '#![targets("x86_64-linux")]\nghost { use Rattle.core.specs as basics };\n',
    }
    inputs = {}
    for name, raw in sources.items():
        lib = root / name
        shutil.copytree(ROOT / name, lib)
        (lib / "src").mkdir()
        path = lib / "src/lib.rt"
        path.write_text(preamble[name] + annotate(raw))
        inputs[name] = path
        edition = "2021" if name == "adler" else "2024"
        (lib / "BUILD.bazel").write_text(
            'load("//bazel:rules.bzl", "rattle_library")\n'
            f'rattle_library(name="{name}", crate_edition="{edition}", const_eval=True, debug_assertions=False, '
            'deps=["//library/std"], visibility=["//visibility:public"])\n')
    if sum(p.read_text().count("#[total]") for p in inputs.values()) != len(CONTRACTS):
        raise ValueError("missing checksum or frame contract")
    folder = root / "client"
    (folder / "src").mkdir(parents=True)
    (folder / "src/main.rs").write_text(client)
    libs = ", ".join(f'"//{root.name}/{n}"' for n in inputs)
    (folder / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_binary")\n'
        'rattle_binary(name="client", crate_edition="2024", debug_assertions=False, o3=True, fallback=False, '
        f'proved=True, deps=["//library/std", {libs}])\n')
    return inputs, client


def reference(root, args, sources, client):
    rust = "\n".join("mod " + name + " {\n" + raw + "}\n" for name, raw in sources.items())
    client = once(client, "// CARGO_CHECKSUM",
                  "assert_eq!(checksum, zlib_rs::adler32::adler32(a as u32, bytes));")
    client = once(client, "// CARGO_COMBINE",
                  "assert_eq!(checksum, zlib_rs::adler32::adler32_combine(a as u32, b as u32, c));")
    program = root / "rust"
    subprocess.run([*args, "-", "-o", program], input=(rust + client).encode(), check=True)
    return program


def build(root, inputs):
    stamp = tree_hash(root)
    label = f"//{root.name}/client"
    app = WORKSPACE / "bazel-bin" / root.name / "client/client"

    def strict():
        result = bazel(label, check=False)
        if (result.returncode or tree_hash(root) != stamp or not app.with_suffix(".verdict").is_file()
                or app.with_suffix(".unproved").exists() or digest(app) != digest(app.with_suffix(".verdict"))):
            raise RuntimeError(result.stderr)
        return digest(app), digest(app.with_suffix(".verdict"))

    good = strict()
    print("strict executable and verdict", *good, flush=True)
    for name, old, bad, symptom in [
        ("adler", "$sum2 += $sum1;", "$sum2 += 1;", "ceiling m ok"),
        ("adler", "*$chunk.get_unchecked($i)", "*$chunk.get_unchecked($i + 1)", "get_unchecked"),
        ("encproof", "sum2 << 16", "sum2 << 15", "grind (pack "),
        ("encproof", "(sum1 | sum2 << 16)", "((sum1 % BASE) | sum2 << 16)", "grind (low, high)"),
        ("scanframe", "stream.len() - rest.len()", "stream.len() - rest.len() + 1", "returns-then-header"),
        ("scanframe", "1 => 1,", "1 => 2,", "let width : size bs"),
        ("scanframe", "0 | 2 =>", "0 | 2 | 3 =>", "let ok : Block bs"),
        ("scanframe", "rest.get(4..)", "rest.get(3..)", "last bs ok ends"),
        ("scanframe", "rest.get(3 + len..)", "rest.get(4 + len..)", "valid ((k.loop-header.invariant.1 n)"),
        ("scanframe", "header & 1 != 0", "header & 2 != 0", "let ends : word bs"),
        ("scanframe", "frames.push(frame)", "frames.push(tail)", "append_assoc step.frames"),
        ("scanframe", "if !stream.is_empty()", "if false", "append-nil cut.frames"),
        ("scanframe", "size.div_ceil(SHARD)", "size.div_ceil(SHARD + 1)", "complete k.args.stream.now parts"),
        ("scanframe", "compressed.saturating_mul(8)", "compressed.saturating_mul(9)", "shard_output_size"),
    ]:
        source = inputs[name]
        original = source.read_text()
        try:
            source.write_text(once(original, old, bad))
            wrong = bazel(label, check=False)
        finally:
            source.write_text(original)
        failed = failures(wrong.stderr) if wrong.returncode else {}
        if (set(failed) != {f"//{root.name}/{name}:{name}"} or symptom not in wrong.stderr
                or any(s in wrong.stderr for s in ["compiler bug:", "nothing named", "has no field", "has no `"])):
            raise RuntimeError(("bad change must fail verification", name, old, wrong.stderr[:1600]))
        print("proof rejected", name, bad, flush=True)
    if strict() != good:
        raise ValueError("changed program or verdict after restoration")
    return app


def compare(work, cargo, checked, encoder):
    counts = Counter()
    records = bytearray()
    expected = []
    for args, answer in codec_samples.cases(work, encoder):
        op, a, b, c, d, payload = args
        counts[op] += 1
        records.extend(struct.pack("<B5Q", op, a, b, c, d, len(payload)))
        records.extend(payload)
        if op == 5 and answer != codec_samples.NONE:
            expected.extend((len(answer), *answer))
        else:
            expected.append(answer)
    original = None
    for program in (cargo, checked, checked, cargo):
        with tempfile.TemporaryDirectory(dir=work) as tmp:
            requests = Path(tmp) / "requests.bin"
            requests.write_bytes(records)
            result = subprocess.run([program], cwd=tmp, capture_output=True, timeout=90)
            if result.returncode or result.stdout or result.stderr or requests.read_bytes() != records:
                raise ValueError((program, result.returncode, result.stdout[:500], result.stderr[:1000]))
            answers = (Path(tmp) / "answers.bin").read_bytes()
        if len(answers) != len(expected) * 8:
            raise ValueError(("wrong response length", program))
        for i, (value,) in enumerate(struct.iter_unpack("<Q", answers)):
            if expected[i] != value:
                raise ValueError(("wrong response", program.name, i, expected[i], value))
        if original is None:
            original = answers
        if original != answers:
            raise ValueError("changed checksum, header or boundary")
    print(dict(counts), "twice, sha256", sha256(answers).hexdigest())


def run(frames=None):
    args, src = adler_combine.source()
    sources = libraries(src)
    before = tree_hash(ROOT)
    with (tempfile.TemporaryDirectory(prefix="codecs_", dir=WORKSPACE) as stage_dir,
          tempfile.TemporaryDirectory() as folder):
        root = Path(stage_dir)
        inputs, client = stage(root, sources)
        rust = reference(Path(folder), args, sources, client)
        checked = build(root, inputs)
        encoder = None
        if frames:
            required = shard_release.selected(frames)
            encoder, _, _ = shard_release.oracle(Path(folder) / "oracle", required)
        compare(Path(folder), rust, checked, encoder)
        if (sources != libraries(src) or tree_hash(src) != adler_combine.SOURCE or tree_hash(ROOT) != before):
            raise ValueError("proof or original changed during verification")
    print("checked nine total functions, rejected all mutations and restored identical code and verdict")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--frames", type=Path, help="release zlib_rs reach for Bald encoder fixtures")
    args = parser.parse_args()
    run(args.frames.resolve(strict=True) if args.frames else None)
