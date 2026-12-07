#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
# /// script
# requires-python = ">=3.13"
# dependencies = ["unicorn==2.1.4"]
# ///
"""Differentially fuzz PE identical code folding against lld-link.

Each case spreads COMDAT functions and read-only COMDAT constants over a few
objects. Functions add a small constant to their argument, to another
function's result (a call) or to a constant (a load), with random alignment
and, sometimes, an associative metadata section; the small value ranges make
many functions identical up to their relocation targets, so folding has to
refine through calls and loads. Some functions are also reached through a
pointer table, and in /OPT:SAFEICF mode the objects carry address-significance
tables (`.addrsig`, clang's -faddrsig), so those stay distinct.

bald, run as lld-link, must fold exactly the functions and constants the
pinned lld-link folds (read from the images' COFF symbol tables), and every
image, folded or not, must compute the value the generator predicts when run
under scripts/pe-emulate.py. Function addresses are never compared by the
program. A run in which lld-link never folds anything fails: it tested
nothing.

Usage: uv run --script scripts/fuzz-icf-semantic-pe.py [seconds] [seed] [--seeds N] [--bald PATH]
           [--arch x64,arm64] [--work DIR]

Exits 1 when any case disagrees; those cases stay in --work.
"""

import argparse
import json
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fuzz_probes import common_arguments, default_bald, new_case, require_tools, resolve_seed, seeds  # noqa: E402
from pe_fuzz_support import (  # noqa: E402
    ENTRY_PROLOGUE, TARGETS, Failure, assemble, compile_c, execute, kernel32, link, run, symbols)


def body(target, kind, value, other):
    """f(x) = x + value (leaf), value + f_other(x) (call) or x + c_other (load)."""
    if target.name == "x64":
        return {
            "leaf": f"leal {value}(%rcx), %eax\nretq\n",
            "call": f"subq $40, %rsp\ncallq f_{other}\naddl ${value}, %eax\naddq $40, %rsp\nretq\n",
            "load": f"movl c_{other}(%rip), %eax\naddl %ecx, %eax\nretq\n",
        }[kind]
    return {
        "leaf": f"add w0, w0, #{value}\nret\n",
        "call": f"stp x29, x30, [sp, #-16]!\nbl f_{other}\nadd w0, w0, #{value}\nldp x29, x30, [sp], #16\nret\n",
        "load": f"adrp x8, c_{other}\nldr w8, [x8, :lo12:c_{other}]\nadd w0, w0, w8\nret\n",
    }[kind]


def generate(case, rng, target, safe):
    count = rng.randint(6, 16)
    constants = [rng.choice((5, 6)) for _ in range(rng.randint(1, 4))]
    functions = []
    for index in range(count):
        # Calls only go to later functions, so evaluation terminates.
        kinds = ["leaf", "load"] + (["call", "call"] if index + 1 < count else [])
        kind = rng.choice(kinds)
        other = (rng.randrange(index + 1, min(count, index + 4)) if kind == "call"
                 else rng.randrange(len(constants)) if kind == "load" else None)
        functions.append({"kind": kind, "value": rng.choice((1, 2)), "other": other,
                          "align": rng.choice((4, 4, 5)), "meta": rng.choice((None, None, 0, 1)),
                          "object": rng.randrange(3)})

    def evaluate(index, x):
        function = functions[index]
        if function["kind"] == "leaf":
            return x + function["value"]
        if function["kind"] == "call":
            return function["value"] + evaluate(function["other"], x)
        return x + constants[function["other"]]

    sources = [[] for _ in range(3)]
    for index, function in enumerate(functions):
        lines = [f'.section .text,"xr",discard,f_{index}', f".p2align {function['align']}", f".globl f_{index}",
                 f"f_{index}:", body(target, function["kind"], function["value"], function["other"]).rstrip("\n")]
        if function["meta"] is not None:
            # Associated metadata: lld-link folds only functions whose associated sections match.
            lines += [f'.section .rdata,"dr",associative,f_{index}', f".byte {function['meta']}"]
        sources[function["object"]].append("\n".join(lines))
    for index, value in enumerate(constants):
        sources[index % 3].append(f'.section .rdata,"dr",discard,c_{index}\n.p2align 2\n.globl c_{index}\n'
                                  f"c_{index}:\n.long {value}")
    inputs = []
    for number, parts in enumerate(sources):
        if parts:
            # An empty address-significance table: nothing here takes an address.
            inputs.append(assemble(case, target, f"part-{number}", "\n".join(parts) + "\n.addrsig\n"))

    taken = sorted(rng.sample(range(count), rng.randint(0, min(4, count))))
    entry = [ENTRY_PROLOGUE, *(f"int f_{index}(int);" for index in range(count)),
             f"int (*volatile table[])(int) = {{ {', '.join(f'f_{index}' for index in taken) or '0'} }};",
             "void mainCRTStartup(void) {", "  unsigned sum = 0;"]
    expected = 0
    for index in range(count):
        entry.append(f"  sum = sum * 31 + f_{index}({index + 1});")
        expected = (expected * 31 + evaluate(index, index + 1)) & 0xFFFFFFFF
    for slot, index in enumerate(taken):
        entry.append(f"  sum = sum * 31 + table[{slot}]({slot + 7});")
        expected = (expected * 31 + evaluate(index, slot + 7)) & 0xFFFFFFFF
    entry += ["  ExitProcess(sum);", "}"]
    (case / "entry.c").write_text("\n".join(entry) + "\n")
    run(["clang", f"--target={target.triple}", "-O1", "-faddrsig", "-fno-stack-protector", "-mno-stack-arg-probe",
         "-c", "entry.c", "-o", "entry.obj"], case)
    inputs = ["entry.obj", *inputs, kernel32(case, target)]
    manifest = {"arch": target.name, "safe": safe, "constants": constants, "functions": functions,
                "taken": taken, "expected": expected, "inputs": inputs}
    (case / "manifest.json").write_text(json.dumps(manifest, indent=1) + "\n")
    return inputs, expected


def partition(case, image):
    """The folded groups: names sharing an address, as a set of frozensets."""
    groups = {}
    for name, address in symbols(case, image, r"[fc]_\d+").items():
        groups.setdefault(address, set()).add(name)
    return {frozenset(group) for group in groups.values()}


def fuzz_case(case, bald, rng, target):
    """(what differs or None, groups lld-link folded, safe mode)."""
    safe = rng.random() < 0.4
    inputs, expected = generate(case, rng, target, safe)
    fold = "/opt:safeicf" if safe else "/opt:icf"
    images = {}
    for linker, label in (("lld", "lld"), (bald, "bald")):
        for mode, flags in (("plain", ["/opt:ref", "/opt:noicf"]), ("icf", ["/opt:ref", fold])):
            out = f"{label}-{mode}.exe"
            result = link(case, linker, out, [*flags, *inputs], target)
            if result.returncode:
                if label == "lld":
                    raise Failure(f"lld-link rejected the case: {result.stderr.strip()[:300]}")
                return f"bald rejected the {mode} link: {result.stderr.strip()[:300]}", 0, safe
            images[label, mode] = out
    for mode in ("plain", "icf"):
        ran = execute(case, images["lld", mode])
        if ran != (expected, None):
            raise Failure(f"lld-link's {mode} image ran to {ran}, expected exit {expected}")
    lld_groups = partition(case, images["lld", "icf"])
    folded = sum(1 for group in lld_groups if len(group) > 1)
    for mode in ("plain", "icf"):
        ran = execute(case, images["bald", mode])
        if ran != (expected, None):
            return f"bald's {mode} image ran to {ran}, expected exit {expected}", folded, safe
    bald_groups = partition(case, images["bald", "icf"])
    if bald_groups != lld_groups:
        only_lld = sorted(sorted(group) for group in lld_groups - bald_groups)
        only_bald = sorted(sorted(group) for group in bald_groups - lld_groups)
        return f"fold groups: lld-link only {only_lld}, bald only {only_bald}", folded, safe
    return None, folded, safe


def main():
    parser = common_arguments(argparse.ArgumentParser(description=__doc__.split("\n\n")[0]))
    parser.add_argument("--arch", default="x64,arm64", help="comma-separated: x64, arm64")
    args = resolve_seed(parser.parse_args())
    require_tools("clang", "llvm-nm")
    bald = str((args.bald or default_bald()).resolve())
    targets = [TARGETS[name] for name in args.arch.split(",")]
    cases = findings = 0
    folds = {}  # (arch, mode) -> [cases, cases lld-link folded something in]
    for seed in seeds(args):
        rng = random.Random(seed)
        target = rng.choice(targets)
        case = new_case(args.work / "icf-semantic-pe", f"{seed}-{target.name}")
        try:
            finding, folded, safe = fuzz_case(case, bald, rng, target)
        except Failure as error:
            print(f"seed {seed} ({target.name}): harness: {error}", flush=True)
            findings += 1
            continue
        cases += 1
        tally = folds.setdefault((target.name, "safeicf" if safe else "icf"), [0, 0])
        tally[0] += 1
        tally[1] += bool(folded)
        if finding:
            findings += 1
            print(f"seed {seed} ({target.name}, {'safeicf' if safe else 'icf'}): FINDING: {finding} "
                  f"(case in {case})", flush=True)
        else:
            for path in case.iterdir():
                path.unlink()
            case.rmdir()
    for (arch, mode), (count, folded) in sorted(folds.items()):
        print(f"  {arch} {mode}: {count} cases, lld-link folded something in {folded}")
    if cases and not any(folded for _count, folded in folds.values()):
        print("FAILED: lld-link folded nothing in any case")
        return 1
    print(f"PE identical code folding: {cases} cases, {findings} disagreeing or failing")
    return 1 if findings or not cases else 0


if __name__ == "__main__":
    sys.exit(main())
