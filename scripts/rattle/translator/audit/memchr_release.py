"""Exercise the generated release package and Bald's actual COFF export consumer."""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import cpu
from cpu import translated
from native_release import compiler
from research import bazel, failures
from verified import ROOT, WORKSPACE, package, single_release, tree_hash

DIR = Path(__file__).parent
COFF = ROOT.parents[2] / "crates/bald-pe-symbol-plan/src/lib.rs"
CASES = dict(edges=24578, alignments=25600, substrings=1520, exports=46657)
EXPECTED = b"24578 25600 1520 46657 288 32 64\n"
DISPATCH = {"memchr_raw", "memrchr_raw", "memchr2_raw", "memrchr2_raw",
            "memchr3_raw", "memrchr3_raw", "count_raw"}


def inputs(path):
    entry, _, expected, read = single_release(path, cpu.REQUEST, "memchr", ["alloc", "default", "std"])
    detector, _, feature = cpu.inputs(path)
    summary = check_edits(entry, read, feature)
    parser, = re.findall(rb"^pub fn coff_local_export_target\(.*?^\}\n", COFF.read_bytes(), re.M | re.S)
    if sha256(parser).hexdigest() != "73eaa99578ff374b7c29f824d319623ed5d9add0ce3b4956412f800a39ca836d":
        raise ValueError("review changed Bald COFF parser")
    return entry["label"], detector, expected, parser, summary


def check_edits(entry, read, feature):
    staged = package(entry["label"], "memchr")
    edits = {item.get("rule"): item for item in entry["transformations"]}
    vector = edits["nominal vector types"]
    package(vector["library"], "rt_simd")
    if (vector != json.loads((staged / "vector-dependency.json").read_bytes())
            or read("vector-probe.json") != {"label": vector["library"], "status": {"stage": "passed MIR"}}):
        raise ValueError("invalid vector evidence")
    storage = edits["private union storage"]
    shapes = storage["inventory"]["shapes"]
    layout = {s["identity"].split("::")[-1]: [s["size"], s["align"]] for s in shapes.values() if s["storage"]}
    uses = Counter("make" if op["make"] else "read" for op in storage["inventory"]["operations"])
    conversions = edits["opaque function storage"]
    if (len(shapes) != 16 or len(storage["reordered"]) != 5 or uses != {"make": 9, "read": 8}
            or layout != {"SearcherKind": [224, 32], "PrefilterKind": [160, 32]}
            or conversions["conversions"] != 14 or len(conversions["sites"]) != 2
            or len(edits["scaled generic widths"]["sites"]) != 3 or not edits["private byte view"]["sites"]):
        raise ValueError("review change in release transformations")
    return dict(label=entry["label"], cpu=feature, vector=vector["library"], variants=layout,
                uses=uses, layouts=len(shapes), conversions=conversions["conversions"])


def proof(label, detector):
    # Try the release library and its tests. Never edit either Bazel target
    # or let the runtime client generate a substitute proof.
    result = bazel(label, check=False)
    return check_proof(result, label, detector)


def check_proof(result, label, detector):
    """Only recognize the observed dependency diagnostics, including tests."""
    if not result.returncode:
        return dict(verdict=True, diagnostics={})
    actions = failures(result.stderr)
    expected = {label + ":memchr", label + ":memchr.tests", detector + ":rt_cpu"}
    if not set(actions).issubset(expected):
        raise RuntimeError(f"unexpected proof targets {actions}")
    messages = [line for line in result.stderr.splitlines() if line.startswith("error:")]
    categories = Counter()
    for message in messages:
        if message in cpu.FOREIGN:
            categories["foreign"] += 1
        elif message == "error: no macro named `quickcheck` is in scope":
            categories["test_macro"] += 1
        elif message.endswith("has goals that proofs/ doesn't answer"):
            categories["unanswered"] += 1
        elif message.startswith("error: no proof can be generated yet for "):
            categories["unavailable"] += 1
        elif message == "error: no rule proves this statement: this makes or follows a raw pointer":
            categories["raw"] += 1
        else:
            raise RuntimeError(f"unexpected proof failure {message}")
    if (sum(row["errors"] for row in actions.values()) != len(messages)
            or categories["foreign"] != actions.get(detector + ":rt_cpu", {}).get("errors", 0)
            or categories["test_macro"] != actions.get(label + ":memchr.tests", {}).get("errors", 0)):
        raise ValueError(f"incomplete proof diagnostics {actions}")
    return dict(verdict=False, diagnostics=categories)


def rust(tmp, source, selected):
    flags = compiler([cpu.REQUEST], ["memchr"], expected={"memchr": selected})
    program = tmp / "native"
    subprocess.run([*flags, "-", "-o", program], input=source, check=True)
    return program


def execute(command, flag=None):
    env = dict(os.environ)
    env.pop("AUDIT_AVX2", None)
    if flag is not None:
        env["AUDIT_AVX2"] = str(flag)
    output = subprocess.run(command, capture_output=True, env=env, check=True, timeout=90)
    log = b"" if flag is None else bytes([flag])
    if output.stderr != log or output.stdout != EXPECTED:
        raise ValueError((command, output.stdout[:200], output.stderr[:40]))


def observed(text, path, native):
    if path not in {"avx2", "sse2"}:
        raise ValueError("unexpected feature path")
    routines = set()
    implementations = set()
    strategies = set()
    instructions = {}
    width = "ymm" if path == "avx2" else "xmm"
    suffix = "avx2" if path == "avx2" else "impl"
    instruction = re.compile(
        r"^0x[0-9a-f]+:\s+(?:[0-9a-f]{2}\s+)+v?(pcmpeqb|pmovmskb)\s+.*%" + width + r"\d+\b")
    for block in text.split("\nIN: ")[1:]:
        name, _, body = block.partition("\n")
        if native:
            match = re.fullmatch(r"_R\w+_6memchr4arch6x86_646memchr(\d+)((?:memr?chr[23]?|count)_raw)9find_(sse2|avx2)", name)
            if match and int(match[1]) != len(match[2]):
                raise ValueError("invalid Rust dispatcher name")
        else:
            match = re.fullmatch(r"memchr::arch::x86_64::memchr::(\w+_raw)::block-\d+::find_(sse2|avx2)", name)
        if match:
            routine, target = match.groups()[-2:]
            routines.add(routine)
            implementations.add(target)
        if strategy := re.fullmatch(r"memchr::memmem::searcher::(\w+)", name):
            strategies.add(strategy[1])
        kernel = re.fullmatch(
            rf"memchr::arch::x86_64::{path}::memchr::impl-(One|Two|Three)::(count|r?find)_raw_{suffix}", name)
        if kernel:
            key = (kernel[1], kernel[2])
            ops = instructions.setdefault(key, set())
            for line in body.splitlines():
                if found := instruction.match(line):
                    ops.add(found[1])
    if routines != DISPATCH or implementations != {path}:
        raise ValueError(f"unexpected dispatch {routines} {implementations} for {path}")
    if native:
        return len(routines)
    expected = {(k, f) for k in ("One", "Two", "Three") for f in ("find", "rfind")} | {("One", "count")}
    if set(instructions) != expected or any(ops != {"pcmpeqb", "pmovmskb"} for ops in instructions.values()):
        raise ValueError(f"review {path} instruction selection {instructions}")
    required = {"searcher_kind_" + strategy for strategy in ["empty", "one_byte", "two_way",
                                                        "two_way_with_prefilter", path]}
    required.add("prefilter_kind_" + path)
    if not required.issubset(strategies):
        raise ValueError(f"missing strategies {required - strategies}")
    return dict(dispatch=len(routines), width=width, loops=len(instructions), strategies=sorted(required))


def trace(tmp, native, out):
    qemu = shutil.which("qemu-x86_64")
    if not qemu:
        raise RuntimeError("the search trace needs qemu-x86_64")
    log = tmp / "instructions"
    report = {}
    for path in ("avx2", "sse2"):
        for name, exe in [("rust", native), ("rattle", out / "logged")]:
            # Rattle always runs on an AVX2 host. Only Rust can run on
            # a CPU with AVX2 absent. Observe the alternate Rattle path
            # by changing just the detector result in the test binary.
            cpu_model = "max,-avx2" if path == "sse2" and name == "rust" else "max"
            force = int(path == "avx2") if name == "rattle" else None
            log.unlink(missing_ok=True)
            execute([qemu, "-cpu", cpu_model, "-d", "in_asm", "-D", log, exe], force)
            report[name + "_" + path] = observed(log.read_text(), path, name == "rust")
    return report


def run(path):
    if os.sysconf("SC_PAGE_SIZE") != 4096:
        raise RuntimeError("the guard-page client requires 4096-byte pages")
    label, detector, selected, parser, info = inputs(path)
    status = proof(label, detector)
    client = (DIR / "memchr_client.rs").read_bytes() + b"\n" + parser
    with (tempfile.TemporaryDirectory() as folder,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="finder_") as stage):
        tmp = Path(folder)
        native = rust(tmp, client, selected)
        out = translated(Path(stage), label, client, True)
        for _ in range(2):
            execute([native])
            execute([out / "queries"])
            execute([out / "logged"], 0)
            execute([out / "logged"], 1)
        coverage = trace(tmp, native, out)
        stamp = tree_hash(Path(stage))
    if inputs(path) != (label, detector, selected, parser, info):
        raise ValueError("changed search inputs")
    print(json.dumps(dict(**info, **status, trace=coverage, repetitions=2, cases=CASES,
                          tested=sum(CASES.values()), runtime_build=stamp, client=sha256(client).hexdigest())))


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve())
