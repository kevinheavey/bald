"""Compare the x86 instruction paths retained by the actual release linkers."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess

import joined
import link_build as link
from measure import digest
from optimized import INSTRUCTIONS, check_instructions
from verified import ROOT, TARGET, tree_hash

FUSED = "bald_input_copy_hash::avx512::copy_hash"
STRIPE = "bald_input_copy_hash::avx512::stripe"
STRING_TABLE = "string table parallel worker"
REQUIRED = {
    **INSTRUCTIONS,
    FUSED: [r"\bvpmuludq\s+zmm", r"\bvmovnt\w+\s+zmmword", r"\bsfence\b"],
    "bald_gc_pre::rank_and_renumber_popcnt": [r"\bpopcnt\s+"],
    "bald_output_strtab::gather": [r"\bprefetcht0\s+"],
    STRING_TABLE: [r"\bmovnt\w+\s+xmmword", r"\bsfence\b"],
}


def survey(run):
    report = run / "report.json"
    manifest = json.loads((run / "invocation.json").read_text())
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=link.REPO, text=True).strip()
    if (manifest["status"] != "succeeded" or manifest["args"][:2] != ["inventory", "bald"]
            or manifest["sha256"]["report.json"] != digest(report)
            or manifest["tools"]["bald_revision"] != revision
            or manifest["tools"]["reach_adapter_sha256"] != digest(ROOT / "compiler/reach.rs")):
        raise ValueError("rerun the release inventory")
    data = json.loads(report.read_text())
    platform = data["platform"]["units"]
    if (set(platform) != set(data["units"]) or data["target"] != TARGET
            or data["flags"] != ["--release", "--bin", "bald"]):
        raise ValueError("wrong unit inventory")
    definitions = {}
    totals = Counter()
    stripe_refs = 0
    for name, config in data["units"].items():
        info = platform[name]
        if info["backend_features"] != ["fxsr", "sse", "sse2", "x87"]:
            raise ValueError(("review the default CPU features", name))
        src = Path(config["source"]).parent
        if "original_sha256" in config and config["original_sha256"] != tree_hash(src):
            raise ValueError(("source changed since inventory", name))
        if link.REPO / "crates" not in src.parents:
            continue
        for owner, evidence in info["owners"].items():
            full = name + "::" + owner.split(":", 2)[2]
            for observation in evidence["observations"]:
                kind = observation["kind"]
                totals[kind] += 1
                if kind == "definition":
                    if full in definitions or not evidence["emitted_by"]:
                        raise ValueError(("unexpected target-specific definition", full))
                    definitions[full] = sorted(set(observation["target_features"]))
                if (kind == "feature-reference" and full == FUSED
                        and observation["target"].split(":", 2)[2] == "avx512::stripe"):
                    stripe_refs += 1
    # The separately named stripe body in rustc's record is inlined into
    # copy_hash after LTO. Check the multiply there with the stores and fence.
    wanted = {s for s in REQUIRED if s.startswith("bald_") and not s.startswith("bald_output_strtab::")}
    if not stripe_refs or set(definitions) != wanted | {STRIPE}:
        raise ValueError(("missing or unaccounted target features", set(definitions) ^ (wanted | {STRIPE})))
    return dict(id=manifest["id"], observations=totals, functions=definitions, stripe_references=stripe_refs)


def instructions(program):
    ranges = {}
    with subprocess.Popen(["nm", "--demangle", "--defined-only", "--print-size", program],
                          stdout=subprocess.PIPE, text=True) as nm:
        for line in nm.stdout:
            parts = line.split(maxsplit=3)
            if len(parts) != 4 or parts[2] not in ["t", "T"]:
                continue
            name = parts[3].strip()
            if name.startswith("rayon::iter::plumbing::bridge_producer_consumer::helper::") and (
                    "bald_output_strtab::write" in name):
                name = STRING_TABLE
            if name in REQUIRED:
                if name in ranges:
                    raise ValueError(("ambiguous optimized function", name))
                ranges[name] = int(parts[0], 16), int(parts[1], 16)
        if nm.wait():
            raise ValueError("missing symbol table")
    if ranges.keys() != REQUIRED.keys():
        raise ValueError(("missing optimized functions", REQUIRED.keys() - ranges.keys()))
    bodies = {}
    for name, (start, size) in ranges.items():
        cmd = ["objdump", "-d", "--no-show-raw-insn", "-M", "intel",
               "--start-address=" + str(start), "--stop-address=" + str(start + size), program]
        code = subprocess.check_output(cmd, text=True)
        bodies[name] = "\n".join(re.findall(r"^\s*[a-f0-9]+:\s+([a-z].*)$", code, re.M))
    return check_instructions(bodies, REQUIRED)


def check(root, run):
    def identities():
        if (root / "owners.json").is_file():
            import owners
            return owners.verify(root)
        selected = link.verify(root)
        return dict(selected, joined=joined.verify(root, selected))

    start = identities()
    results = survey(run)
    results["checks"] = REQUIRED
    results["images"] = dict(start["images"])
    if "producer" not in start:
        results["images"]["joined"] = start["joined"]
    # Rust, Rattle and tracing use one identical Cargo executable with
    # different producers. Inspect each *distinct* executable once.
    results["counts"] = {name: instructions(root / name / "bald") for name in ("native", "rattle", "joined")}
    if any(r != results["counts"]["native"] for r in results["counts"].values()):
        raise ValueError(("optimized instruction counts differ", results["counts"]))
    if start != identities():
        raise ValueError("linker changed")
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("images", type=Path)
    parser.add_argument("inventory", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.images.resolve(), args.inventory.resolve()), indent=2, sort_keys=True))
