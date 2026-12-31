"""Prove the stock byte-distance call and compare the three source forms."""
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from measure import digest
from research import bazel
from verified import ROOT, WORKSPACE, tree_hash

HERE = ROOT / "audit/pointer_distance"
BUILD = """load("//bazel:rules.bzl", "rattle_binary")
rattle_binary(name="dist", deps=["//library/std"], crate_edition="2024",
              const_eval=True, debug_assertions=False, o3=True, fallback=False, proved=True)
"""
MODULES = {"plain": "plain.rs", "dialect": "dialect.rt", "native": "native.rt"}
POST = "ensures { result ≡ specs.distance start end }"


def prepare(folder):
    for name in ["src", "proofs", "specs"]:
        (folder / name).mkdir()
    shutil.copyfile(HERE / "main.rs", folder / "src/main.rs")
    shutil.copyfile(HERE / "Distance.antt", folder / "specs/Lib.antt")
    (folder / "BUILD.bazel").write_text(BUILD)
    prefix, step = (HERE / "Lib.antt.in").read_text().split("-- Repeat per module\n")
    proof = prefix
    for name in MODULES:
        # The .rs function has the ordinary safety contract. Its body proof
        # derives the same arithmetic fact but cannot export a written post.
        post = "tt" if name == "plain" else "record { lower = found }"
        proof += step.replace("@module@", name).replace("@post@", post) + "\n"
    (folder / "proofs/Lib.antt").write_text(proof)
    return proof


def run_cases(program):
    # The three counts also identify skipped negative or one-past tests.
    for _ in range(2):
        result = subprocess.run([program], capture_output=True, timeout=30, check=True)
        if result.stdout != b"257 32896 32896\n" or result.stderr:
            raise ValueError((program, result))


def reference(folder):
    shutil.copyfile(HERE / "main.rs", folder / "main.rs")
    for name in MODULES:
        shutil.copyfile(HERE / "distance.rs", folder / (name + ".rs"))
    program = folder / "rust"
    subprocess.run(["rustc", "-O", "--edition=2024", folder / "main.rs", "-o", program], check=True)
    run_cases(program)
    symbols = subprocess.check_output(["nm", "-CS", program], text=True)
    # Rust may merge identical functions. Check every remaining copy.
    kept = [row.split() for row in symbols.splitlines() if re.search(r"main::(plain|dialect|native)::distance$", row)]
    if not kept:
        raise ValueError("missing Rust reference")
    return [instructions(program, *row) for row in kept]


def instructions(binary, address, size, kind, symbol):
    start, length = int(address, 16), int(size, 16)
    data = bytearray()
    ops = []
    text = subprocess.check_output(["objdump", "-dw", f"--start-address={start}",
                                    f"--stop-address={start + length}", binary], text=True)
    for line in text.splitlines():
        if not re.match(r"^\s*[0-9a-f]+:\t", line):
            continue
        location, raw, op = line.split("\t", 2)
        if int(location[:-1], 16) != start + len(data) or "call" in op or "%rip" in op:
            raise ValueError(f"unexpected nonlocal operation in {symbol}")
        data.extend(bytes.fromhex(raw))
        ops.append(op.strip())
    if not length or len(data) != length or kind.lower() != "t":
        raise ValueError(f"incomplete function {symbol}")
    return dict(code=data.hex(), instructions=ops)


def trial(folder, proof, changed):
    body = (HERE / "distance.rs").read_text()
    for name, path in MODULES.items():
        code = body
        if name != "plain":
            post = POST.replace("start end", "end start") if changed == name else POST
            code = body.replace("isize {", "isize\n    " + post + "\n{")
            if code.count(post) != 1:
                raise ValueError("missing postcondition")
        if name == "dialect":
            code = "#![dialect(Rust)]\n" + code
        (folder / "src" / path).write_text(code)
    stamp = tree_hash(folder)
    result = bazel(f"//{folder.name}:dist", check=False)
    if stamp != tree_hash(folder):
        raise ValueError("changed proof inputs")
    if changed:
        lines = proof.splitlines()
        anchor = lines.index(f"  pub {changed}-distance-by_hand : goals.{changed}-distance")
        at = next(i + 1 for i, text in enumerate(lines) if i > anchor and "lower = found" in text)
        messages = [l for l in result.stderr.splitlines() if l.startswith("error:")]
        if (not result.returncode or len(messages) != 1
                or not messages[0].startswith(f"error: expected type `contracts.{changed}-distance-ensures-as-written ")
                or f"/proofs/Lib.antt:{at}:" not in result.stderr or "found 1 error" not in result.stderr):
            raise ValueError(("unexpected reversed contract result", changed, result.stderr[-2000:]))
        print(json.dumps(dict(rejected=changed, inputs=stamp)), flush=True)
        return
    if result.returncode:
        raise ValueError(result.stderr[-3000:])
    binary = WORKSPACE / "bazel-bin" / folder.name / "dist"
    if digest(binary.with_suffix(".verdict")) != digest(binary):
        raise ValueError("mismatched pointer verdict")
    run_cases(binary)
    symbols = subprocess.check_output(["nm", "-CS", binary], text=True).splitlines()
    bodies = {}
    addresses = set()
    for name in MODULES:
        row, = [l.split() for l in symbols if l.endswith(f" dist::{name}::distance")]
        addresses.add(row[0])
        bodies[name] = instructions(binary, *row)
    if len(addresses) != 3 or len({b["code"] for b in bodies.values()}) != 1:
        raise ValueError(("review changed compiled bodies", bodies))
    observed = dict(inputs=stamp, cases=257 ** 2, repeated=2, binary_and_verdict=digest(binary),
                    proof=sha256(proof.encode()).hexdigest(), functions=bodies)
    print(json.dumps(observed), flush=True)
    return observed


def main():
    stamp = tree_hash(HERE)
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(dict(rust=reference(Path(tmp)))), flush=True)
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="distance_") as tmp:
        folder = Path(tmp)
        proof = prepare(folder)
        first = trial(folder, proof, None)
        for name in ("dialect", "native"):
            trial(folder, proof, name)
        if first != trial(folder, proof, None):
            raise ValueError("restoration changed the generated verdict")
    if stamp != tree_hash(HERE):
        raise ValueError("changed pointer sources")


if __name__ == "__main__":
    main()
