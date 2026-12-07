#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
# /// script
# requires-python = ">=3.13"
# dependencies = ["unicorn==2.1.4"]
# ///
"""Differentially fuzz PE /OPT:REF reachability graphs.

The PE counterpart of fuzz-gc-semantic.py. Each case generates one COMDAT
function per node, with randomized strong and weak relocation edges (data
words after the code, never executed), associative COMDAT "bridge" sections
that carry an edge while their parent lives, and an archive of some nodes.
Roots are the entry point's calls, /INCLUDE, /EXPORT, nodes in non-COMDAT
sections (which /OPT:REF never discards) and .CRT$XCU initializer entries.

Each case is an MSVC-mode link or, at random, a /lldmingw one: LLVM's weak
externals (a GNU-style alias to an absolute default) collide with a strong
definition under MSVC rules, so weak edges appear only in MinGW mode.

An independent model computes archive extraction (before collection: an edge
from a node later discarded still loads its target) and the live closure.
The pinned lld-link must reproduce the model before bald, run as lld-link,
is compared with it: the same nodes and bridges defined in the image's COFF
symbol table (/debug:symtab), and the same result when both images run under
scripts/pe-emulate.py.

Usage: uv run --script scripts/fuzz-gc-semantic-pe.py [seconds] [seed] [--seeds N] [--bald PATH]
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
    ENTRY_PROLOGUE, TARGETS, Failure, archive, assemble, compile_c, execute, kernel32, link, symbols)


def node_source(target, index, edges, comdat):
    """Node `index` returns index + 1; its edges are data words after the code."""
    section = f'.section .text,"xr",discard,node_{index}' if comdat else ".text"
    lines = [section, ".p2align 4", f".globl node_{index}", f"node_{index}:", target.ret(index + 1).rstrip("\n"),
             ".p2align 3"]
    bridges = []
    for ordinal, (other, weak, bridge) in enumerate(edges):
        if weak:
            lines.append(f".weak node_{other}")
        if bridge:
            # Associative to this node's COMDAT: kept exactly when the node is.
            bridges += [f'.section .rdata,"dr",associative,node_{index}', ".p2align 3",
                        f".globl bridge_{index}_{ordinal}", f"bridge_{index}_{ordinal}:", f".quad node_{other}"]
        else:
            lines.append(f".quad node_{other}")
    if bridges and not comdat:
        # Association needs a COMDAT parent; a plain node keeps its bridges as plain data.
        bridges = [line for line in bridges if not line.startswith(".section")]
        bridges.insert(0, '.section .rdata,"dr"')
    return "\n".join(lines + bridges) + "\n"


def entry_source(roots):
    lines = [ENTRY_PROLOGUE, *(f"unsigned node_{root}(void);" for root in roots),
             "void mainCRTStartup(void) {", "  unsigned sum = 0;"]
    lines += [f"  sum += node_{root}();" for root in roots]
    lines += ["  ExitProcess(sum);", "}"]
    return "\n".join(lines) + "\n"


def closure(roots, edges, loaded):
    live = set(roots) & loaded
    pending = list(live)
    while pending:
        source = pending.pop()
        for other, _weak, _bridge in edges[source]:
            if other in loaded and other not in live:
                live.add(other)
                pending.append(other)
    return live


def model_loaded(direct, archived, edges, strong_roots):
    loaded = set(direct)
    pending = list(direct)
    requested = set(strong_roots)
    while True:
        for source in pending:
            requested.update(other for other, weak, _bridge in edges[source] if not weak)
        new = (requested & archived) - loaded
        if not new:
            return loaded
        loaded.update(new)
        pending = list(new)


def generate(case, rng, target, mingw):
    count = rng.randint(6, 18)
    archived = {index for index in range(count) if rng.random() < 0.35}
    if len(archived) == count:
        archived.remove(rng.randrange(count))
    direct = set(range(count)) - archived
    edges = []
    for source in range(count):
        choices = [other for other in range(count) if other != source]
        rng.shuffle(choices)
        row = []
        # Sparse edges and few roots, so most cases collect something.
        for other in choices[:rng.choice((0, 0, 1, 1, 2, 3))]:
            # A weak external never loads an archive member, so weak edges
            # point only at nodes that are always loaded.
            weak = mingw and other in direct and rng.random() < 0.25
            row.append((other, weak, rng.random() < 0.35))
        edges.append(row)
    entry_roots = set(rng.sample(range(count), rng.randint(1, 2)))
    forced = {index for index in range(count) if rng.random() < 0.06}
    exported = {index for index in range(count) if rng.random() < 0.05}
    plain = {index for index in direct if rng.random() < 0.06}
    initializers = {index for index in range(count) if rng.random() < 0.05}

    loaded = model_loaded(direct, archived, edges, entry_roots | forced | exported | initializers)
    expected = closure(entry_roots | forced | exported | plain | initializers, edges, loaded)
    bridges = {f"bridge_{source}_{ordinal}" for source in expected
               for ordinal, (_other, _weak, bridge) in enumerate(edges[source]) if bridge}

    for index in range(count):
        assemble(case, target, f"node-{index}", node_source(target, index, edges[index], index not in plain))
    inputs = [compile_c(case, target, "entry", entry_source(sorted(entry_roots)))]
    if initializers:
        # .CRT$XCU is a plain section: kept whole, so its words are roots.
        words = "".join(f".quad node_{index}\n" for index in sorted(initializers))
        inputs.append(assemble(case, target, "initializers", f'.section .CRT$XCU,"dr"\n{words}'))
    inputs += [f"node-{index}.obj" for index in sorted(direct)]
    if archived:
        inputs.append(archive(case, "nodes.lib", [f"node-{index}.obj" for index in sorted(archived)]))
    inputs.append(kernel32(case, target))
    arguments = [*(["/lldmingw"] if mingw else []), "/opt:ref", "/opt:noicf", *(f"/include:node_{index}" for index in sorted(forced)),
                 *(f"/export:node_{index}" for index in sorted(exported)), *inputs]
    manifest = {"arch": target.name, "mingw": mingw, "count": count, "edges": edges, "archived": sorted(archived),
                "entry_roots": sorted(entry_roots), "forced": sorted(forced), "exported": sorted(exported),
                "plain": sorted(plain), "initializers": sorted(initializers), "loaded": sorted(loaded),
                "expected": sorted(expected), "expected_bridges": sorted(bridges), "arguments": arguments}
    (case / "manifest.json").write_text(json.dumps(manifest, indent=1) + "\n")
    return arguments, expected, bridges, sum(index + 1 for index in entry_roots), len(loaded - expected)


def observe(case, image):
    nodes = {int(name.split("_")[1]) for name in symbols(case, image, r"node_\d+")}
    return nodes, set(symbols(case, image, r"bridge_\d+_\d+")), execute(case, image)


def fuzz_case(case, bald, rng, target):
    """(what differs or None, nodes collected, MinGW mode)."""
    mingw = rng.random() < 0.4
    arguments, expected, bridges, total, collected = generate(case, rng, target, mingw)
    reference = link(case, "lld", "lld.exe", arguments, target)
    if reference.returncode:
        raise Failure(f"lld-link rejected the case: {reference.stderr.strip()[:300]}")
    lld_nodes, lld_bridges, lld_run = observe(case, "lld.exe")
    # lld-link must follow the model before it is the reference.
    if lld_nodes != expected or lld_bridges != bridges:
        raise Failure(f"lld-link live set {sorted(lld_nodes)} {sorted(lld_bridges)}, "
                      f"model {sorted(expected)} {sorted(bridges)}")
    if lld_run != (total, None):
        raise Failure(f"lld-link's image ran to {lld_run}, expected exit {total}")
    candidate = link(case, bald, "bald.exe", arguments, target)
    if candidate.returncode:
        return f"bald rejected the link: {candidate.stderr.strip()[:300]}", collected, mingw
    bald_nodes, bald_bridges, bald_run = observe(case, "bald.exe")
    finding = None
    if bald_nodes != lld_nodes:
        finding = f"live nodes: lld-link {sorted(lld_nodes)}, bald {sorted(bald_nodes)}"
    elif bald_bridges != lld_bridges:
        finding = f"live bridges: lld-link {sorted(lld_bridges)}, bald {sorted(bald_bridges)}"
    elif bald_run != lld_run:
        finding = f"execution: lld-link {lld_run}, bald {bald_run}"
    return finding, collected, mingw


def main():
    parser = common_arguments(argparse.ArgumentParser(description=__doc__.split("\n\n")[0]))
    parser.add_argument("--arch", default="x64,arm64", help="comma-separated: x64, arm64")
    args = resolve_seed(parser.parse_args())
    require_tools("clang", "llvm-nm")
    bald = str((args.bald or default_bald()).resolve())
    targets = [TARGETS[name] for name in args.arch.split(",")]
    cases = findings = 0
    collected = {}  # (arch, mode) -> [cases, nodes collected]
    for seed in seeds(args):
        rng = random.Random(seed)
        target = rng.choice(targets)
        case = new_case(args.work / "gc-semantic-pe", f"{seed}-{target.name}")
        try:
            finding, dropped, mingw = fuzz_case(case, bald, rng, target)
        except Failure as error:
            print(f"seed {seed} ({target.name}): harness: {error}", flush=True)
            findings += 1
            continue
        cases += 1
        tally = collected.setdefault((target.name, "mingw" if mingw else "msvc"), [0, 0])
        tally[0] += 1
        tally[1] += dropped
        if finding:
            findings += 1
            print(f"seed {seed} ({target.name}): FINDING: {finding} (case in {case})", flush=True)
        else:
            for path in case.iterdir():
                path.unlink()
            case.rmdir()
    for (arch, mode), (count, dropped) in sorted(collected.items()):
        print(f"  {arch} {mode}: {count} cases, {dropped} loaded nodes collected")
    # Cases where nothing was ever collected would pass while testing nothing.
    if cases and not sum(dropped for _count, dropped in collected.values()):
        print("FAILED: no case collected anything")
        return 1
    print(f"PE /OPT:REF reachability: {cases} cases, {findings} disagreeing or failing")
    return 1 if findings or not cases else 0


if __name__ == "__main__":
    sys.exit(main())
