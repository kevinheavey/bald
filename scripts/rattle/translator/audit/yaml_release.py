"""Check Bald's generated YAML scanner and reader against LLVM's recorded walks."""
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

import cpu
from measure import measure
import memchr_release
from native_release import build
from research import bazel, trial
from verified import ROOT, TARGET, WORKSPACE, package, release_probe, tree_hash

REQUEST = "bald-llvm-yaml"
NAME = REQUEST.replace("-", "_")
SCANNER = NAME + "_scanner"
MEM = "memchr"
FEATURES = {MEM: ["alloc", "default", "std"], SCANNER: [], NAME: []}
DRIVER = Path(__file__).with_suffix(".rs")
CORPUS = ROOT.parents[2] / "crates" / REQUEST / "tests/llvm/cases.jsonl"
CORPUS_HASH = "120940595ced661cbb074e0512e80fdbde65792589ac5e1f578b9281e0c15e12"
HELPER = "__rattle_extract_token_value"


def corpus():
    raw = CORPUS.read_bytes()
    if sha256(raw).hexdigest() != CORPUS_HASH:
        raise ValueError("review the LLVM cases")
    result = []
    # Split on bytes. Some valid JSON strings contain Unicode line separators.
    for line in raw.splitlines():
        row = json.loads(line)
        result.append((row["input"].encode(), row["llvm"].encode()))
    return result


def inputs(run):
    manifest, read = release_probe(run, REQUEST)
    plan = read("plan.json")
    probes = read("probes.json")
    units = read("cargo-units.json")["units"]
    entries = {k.replace("-", "_"): v for k, v in plan["packages"].items()}
    if (manifest["status"] != "succeeded" or plan["target"] != TARGET or plan["roots"] != [REQUEST]
            or set(entries) != set(FEATURES) or len(units) != len(FEATURES)
            or probes != {n: {"stage": "passed MIR"} for n in plan["packages"]}):
        raise ValueError("expected a complete YAML release projection")
    expected, staged, sources = {}, {}, {}
    for unit in units:
        name = unit["target"]["name"]
        entry = entries[name]
        if (not entry["eligible"] or unit["profile"]["name"] != "release"
                or entry["cargo_profile"] != unit["profile"] or unit["platform"] != TARGET
                or entry["package_id"] != unit["pkg_id"] or name in staged
                or unit["features"] != FEATURES[name] or entry["features"] != FEATURES[name]):
            raise ValueError("unexpected unit " + name)
        staged[name] = package(entry["label"], name)
        sources[name] = Path(unit["target"]["src_path"]).parent
        expected[name] = dict(original_sha256=tree_hash(sources[name]),
                              package_id=unit["pkg_id"], features=unit["features"])
        if name == MEM:
            detector, _, feature = cpu.checked_unit(manifest, read, entry, unit)
            memchr_release.check_edits(entry, read, feature)
    check_moves(entries, sources, staged, expected)
    return {n: e["label"] for n, e in entries.items()}, staged, expected, detector


def check_moves(entries, sources, staged, expected):
    field = b"token.value"
    original = (sources[NAME] / "lib.rs").read_bytes()
    site = dict(consumer=REQUEST, provider=REQUEST + "-scanner", record="Token", field="value",
                helper=HELPER, cleanup=[], reason="sole owning field", byte=original.index(field))
    if original.count(field) != 1:
        raise ValueError("ambiguous token consumption")
    replacement = f"::{SCANNER}::{HELPER}(token)".encode()
    helper = (f"\n#[doc(hidden)]\n#[inline(always)]\npub fn {HELPER}(owner: Token) -> String "
              "{ owner.value }\n").encode()
    for name in (SCANNER, NAME):
        change, = entries[name]["transformations"]
        if (change["rule"] != "owned field extraction" or change["sites"] != [site]
                or change["original_sha256"] != expected[name]["original_sha256"]):
            raise ValueError("unexpected ownership change " + name)
        before, after = sources[name], staged[name] / "src"
        if sorted(f.name for f in before.iterdir()) != sorted(f.name for f in after.iterdir()):
            raise ValueError("unexpected module change")
        for file in before.iterdir():
            text = file.read_bytes()
            if file.name == "lib.rs":
                text = text + helper if name == SCANNER else text.replace(field, replacement)
            if text != (after / file.name).read_bytes():
                raise ValueError("unexpected edit to " + str(file))


def controls(folder, dirs, expected, driver):
    # Keep Cargo's optimized memchr in both Rust builds. This control
    # changes only the public helper and the move which calls it.
    args, _, _ = build([REQUEST], [MEM, SCANNER, NAME], expected=expected)
    out = {"original": folder / "original", "extract": folder / "extract"}
    subprocess.run([*args, "--crate-name=yaml_driver", "-", "-o", out["original"]], input=driver, check=True)
    flags, externs = args[:], {}
    while "--extern" in flags:
        first = flags.index("--extern")
        name, path = flags[first + 1].split("=", 1)
        externs[name] = path
        del flags[first:first + 2]
    flags += ["-L", f"dependency={folder}"]
    deps = ["--extern", f"{MEM}={externs[MEM]}"]
    for name in (SCANNER, NAME):
        lib = folder / f"lib{name}.rlib"
        subprocess.run([*flags, "--crate-type=rlib", "--crate-name", name, *deps,
                        dirs[name] / "src/lib.rs", "-o", lib], check=True)
        deps += ["--extern", f"{name}={lib}"]
    subprocess.run([*flags, *deps, "--crate-name=yaml_driver", "-", "-o", out["extract"]], input=driver, check=True)
    return out


def translated(folder, labels, detector, driver):
    stamp = tree_hash(folder)
    label = labels[NAME]
    attempt = bazel(label, check=False)
    if attempt.returncode == 0:
        raise ValueError("the parser proof passed, review a strict client")
    # The two YAML crates should add no errors of their own. Inspect every
    # dependency action, including tests built as part of the verdict.
    print(json.dumps(memchr_release.check_proof(attempt, labels[MEM], detector)), flush=True)
    if tree_hash(folder) != stamp:
        raise RuntimeError("proof input changed")
    return trial(folder, "yaml_driver", driver, [label], attempt.stderr, stamp, checked=label, foreign=True)


def framed(cases):
    return b"".join(struct.pack("<I", len(field)) + field for pair in cases for field in pair)


def audit(run):
    inputs_before = inputs(run)
    labels, dirs, expected, detector = inputs_before
    cases = corpus()
    blocks = [pair for pair in cases if b"block value=" in pair[1]]
    errors = sum(b"failed=1 " in row for _, row in cases)
    print("LLVM walks", len(cases), "with block scalars", len(blocks), "failed", errors, flush=True)
    driver = DRIVER.read_bytes()
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="yaml_checks_") as ws):
        folder = Path(tmp)
        programs = controls(folder, dirs, expected, driver)
        programs["rattle"] = translated(Path(ws), labels, detector, driver)
        for name, program in programs.items():
            symbols = subprocess.check_output(["nm", "--defined-only", program])
            print(name, "retained extraction symbol", HELPER.encode() in symbols, flush=True)
        for group, selected, loops in (("all", cases, 30), ("blocks", blocks, 200)):
            path = folder / group
            data = framed(selected)
            path.write_bytes(data)
            size = sum(len(output) for _, output in selected)
            for name, program in programs.items():
                for _ in range(2):
                    observed = subprocess.run([program, path, "1"], capture_output=True, timeout=60)
                    if (observed.returncode or observed.stderr
                            or observed.stdout != f"{len(selected)} {size}\n".encode()):
                        raise RuntimeError((name, group, observed.returncode, observed.stderr[:500]))
                print(name, group, "matched twice", len(selected), size, flush=True)
            measure(programs, f"{len(selected)} {size * loops}\n".encode(), args=[str(path), str(loops)])
            if path.read_bytes() != data:
                raise ValueError("corpus changed while timing")
    if inputs(run) != inputs_before or driver != DRIVER.read_bytes() or corpus() != cases:
        raise ValueError("input changed")


if __name__ == "__main__":
    audit(Path(sys.argv[1]).resolve(strict=True))
