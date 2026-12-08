#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
# /// script
# requires-python = ">=3.13"
# dependencies = ["unicorn==2.1.4"]
# ///
"""Semantically fuzz PE initializer and terminator order (.CRT$X* grouping).

The PE counterpart of fuzz-init-order.py. Units place pointers to functions
that log their id in grouped sections, `.CRT$XI*`, `.CRT$XC*` and `.CRT$XT*`,
under random suffixes. The program's own start object brackets each table
with `$XxA` and `$XxZ` markers and walks it, as the CRT's _initterm does,
then prints the log. Grouped sections sort by the text after `$`, ties
keeping input order. Some units are archive members, loaded only when the
program names them. C++ inline-variable initializers are `.CRT$XCU` entries
associative to a selectany COMDAT defined in several units: only the copy
the linker selects (the first loaded) runs, and under /OPT:REF only for a
variable the program uses. MSVC-style links only: MinGW objects carry no
such entries, and GNU ld 2.44 keeps some discarded copies' anyway.

A model predicts the log. Each case links MSVC style (the pinned lld-link
against bald as lld-link, x64 or ARM64) or MinGW style (GNU ld 2.44 against
bald as ld, x64, when scripts/build-gnu-ld.sh has built it); the reference
must print the model's log under scripts/pe-emulate.py before bald's image is
compared with it.

Usage: uv run --script scripts/fuzz-init-order-pe.py [seconds] [seed] [--seeds N] [--bald PATH]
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
    KERNEL32, TARGETS, WRITE_PROLOGUE, Failure, archive, compile_c, execute, kernel32, link, link_gnu, mingw_ld)

TABLES = ("XI", "XC", "XT")
SUFFIXES = ("B", "L", "M", "T", "U", "U", "U", "UA", "U1", "Y")


def unit_source(unit, sections):
    """A unit's logging functions and, in one top-level asm block, its table
    sections in creation order."""
    lines = ["extern int log_[]; extern int log_n;", f"int anchor_{unit}(void) {{ return {unit}; }}"]
    asm = []
    for section in sections:
        for entry in section["entries"]:
            lines.append(f"void {entry['function']}(void) {{ log_[log_n++] = {entry['id']}; }}")
        if section["inline"] is not None:
            name = f"inline_{section['inline']}"
            asm += [f'.section .data,\\"dw\\",discard,{name}', f".globl {name}", ".p2align 2", f"{name}: .long 7",
                    f'.section .CRT${section["table"]}{section["suffix"]},\\"dr\\",associative,{name}']
        else:
            asm.append(f'.section .CRT${section["table"]}{section["suffix"]},\\"dr\\"')
        asm.append(".p2align 3")
        asm += [f".quad {entry['function']}" for entry in section["entries"]]
    lines.append('__asm__("' + "\\n".join(asm) + '\\n");')
    return "\n".join(lines) + "\n"


def entry_source(anchors, used_inlines):
    markers = []
    for table in TABLES:
        for end in ("A", "Z"):
            name = f"__{table.lower()}_{end.lower()}"
            markers += [f'.section .CRT${table}{end},\\"dr\\"', ".p2align 3", f".globl {name}", f"{name}: .quad 0"]
    lines = [WRITE_PROLOGUE, "int log_[1024]; int log_n;", "typedef void (*fn)(void);",
             "extern fn __xi_a[], __xi_z[], __xc_a[], __xc_z[], __xt_a[], __xt_z[];",
             *(f"int anchor_{unit}(void);" for unit in anchors),
             *(f"extern int inline_{index};" for index in used_inlines),
             "static void walk(fn *at, fn *end) {",
             # The markers are distinct objects: keep the comparison opaque.
             '  __asm__ volatile("" : "+r"(at), "+r"(end));',
             "  for (; at < end; at++) if (*at) (*at)();", "}",
             "void mainCRTStartup(void) {", "  walk(__xi_a, __xi_z);", "  walk(__xc_a, __xc_z);",
             "  volatile int used = 0;", *(f"  used += anchor_{unit}();" for unit in anchors),
             *(f"  used += inline_{index};" for index in used_inlines), "  walk(__xt_a, __xt_z);",
             "  for (int i = 0; i < log_n; i++) put_number(log_[i]);", "  ExitProcess(log_n);", "}",
             '__asm__("' + "\\n".join(markers) + '\\n");']
    return "\n".join(lines) + "\n"


def generate(case, rng, target, mode):
    count = rng.randint(2, 5)
    # MinGW objects carry no associative .CRT$XCU initializers (GCC and clang
    # use .ctors there). GNU ld 2.44 also runs those of the copies it
    # discards, so an initializer can run once per copy; bald runs only the
    # selected copy's, as lld-link does (a subsequence of GNU ld's).
    inline_count = 0 if mode == "gnu" else rng.randint(0, 3)
    archived = {unit for unit in range(count) if rng.random() < 0.35}
    if len(archived) == count:
        archived.remove(rng.randrange(count))
    direct = [unit for unit in range(count) if unit not in archived]
    # Every inline variable has a definition outside the archive, so naming it
    # never extracts a member: which copy is selected stays a question of load order.
    definers = {index: {rng.choice(direct)} | {unit for unit in range(count) if rng.random() < 0.4}
                for index in range(inline_count)}
    units = []
    for unit in range(count):
        sections = []
        for slot in range(rng.randint(1, 4)):
            table, suffix = rng.choice(TABLES), rng.choice(SUFFIXES)
            entry = {"function": f"u{unit}_s{slot}", "id": 100 * (unit + 1) + slot}
            # Same-named plain sections in one object are one section.
            existing = next((s for s in sections if s["inline"] is None and (s["table"], s["suffix"]) == (table, suffix)),
                            None)
            if existing:
                existing["entries"].append(entry)
            else:
                sections.append({"table": table, "suffix": suffix, "inline": None, "entries": [entry]})
        for index in sorted(index for index, units_ in definers.items() if unit in units_):
            entry = {"function": f"u{unit}_inline{index}", "id": 10000 + 100 * (unit + 1) + index}
            sections.insert(rng.randrange(len(sections) + 1),
                            {"table": "XC", "suffix": "U", "inline": index, "entries": [entry]})
        units.append(sections)
        compile_c(case, target, f"unit-{unit}", unit_source(unit, sections), mingw=mode == "gnu")

    anchors = sorted(unit for unit in archived if rng.random() < 0.6)
    gc = rng.random() < 0.5
    used_inlines = sorted(index for index in range(inline_count) if not gc or rng.random() < 0.6)
    compile_c(case, target, "entry", entry_source(anchors, used_inlines), mingw=mode == "gnu")
    order = list(direct)
    rng.shuffle(order)
    # MinGW builds archive with ar (GNU format), and GNU ld extracts from
    # either kind in member order; lld-link /lib stores members reversed, and
    # lld-link walks its sorted index by name, here the unit order.
    gnu_format = mode == "gnu" and rng.random() < 0.5
    reversed_members = mode == "gnu" and not gnu_format
    # Extracted members follow every object, in archive order.
    loaded = order + (anchors[::-1] if reversed_members else anchors)
    selected = {index: next(unit for unit in loaded if unit in definers[index]) for index in range(inline_count)}
    expected = []
    for table in TABLES:
        items = []
        for position, unit in enumerate(loaded):
            for created, section in enumerate(units[unit]):
                if section["table"] != table:
                    continue
                if section["inline"] is not None and (selected[section["inline"]] != unit
                                                      or section["inline"] not in used_inlines):
                    continue
                # lld-link reads an object's associative sections after its others.
                associative = section["inline"] is not None
                for slot, entry in enumerate(section["entries"]):
                    items.append(((section["suffix"], position, associative, created, slot), entry["id"]))
        expected += [identifier for _key, identifier in sorted(items)]

    objects = ["entry.obj", *(f"unit-{unit}.obj" for unit in order)]
    library = [archive(case, "units.a" if gnu_format else "units.lib",
                       [f"unit-{unit}.obj" for unit in sorted(archived)], gnu=gnu_format)] if archived else []
    if mode == "gnu":
        arguments = [*(["--gc-sections"] if gc else []), *objects, *library, kernel32(case, target, KERNEL32)]
    else:
        arguments = ["/opt:ref" if gc else "/opt:noref", *objects, *library, kernel32(case, target, KERNEL32)]
    manifest = {"arch": target.name, "mode": mode, "gc": gc, "units": units, "archived": sorted(archived),
                "anchors": anchors, "order": order, "definers": {k: sorted(v) for k, v in definers.items()},
                "used_inlines": used_inlines, "selected": selected, "expected": expected, "arguments": arguments}
    (case / "manifest.json").write_text(json.dumps(manifest, indent=1) + "\n")
    return arguments, expected


def fuzz_case(case, bald, rng, target, mode):
    """What differs between bald and the reference, or None."""
    arguments, expected = generate(case, rng, target, mode)
    if mode == "gnu":
        reference, candidate = link_gnu(case, "gnu", "ref.exe", arguments), link_gnu(case, bald, "bald.exe", arguments)
    else:
        reference = link(case, "lld", "ref.exe", arguments, target)
        candidate = link(case, bald, "bald.exe", arguments, target)
    if reference.returncode:
        raise Failure(f"the reference rejected the case: {reference.stderr.strip()[:300]}")
    want = (len(expected), None, "".join(f"{identifier} " for identifier in expected))
    ran = execute(case, "ref.exe", output=True)
    if ran != want:
        raise Failure(f"the reference printed {ran}, the model {want}")
    if candidate.returncode:
        return f"bald rejected the link: {candidate.stderr.strip()[:300]}"
    ran = execute(case, "bald.exe", output=True)
    if ran != want:
        return f"bald printed {ran[2]!r} (exit {ran[0]}, fault {ran[1]}), the reference {want[2]!r}"
    return None


def main():
    parser = common_arguments(argparse.ArgumentParser(description=__doc__.split("\n\n")[0]))
    parser.add_argument("--arch", default="x64,arm64", help="comma-separated: x64, arm64")
    args = resolve_seed(parser.parse_args())
    require_tools("clang", "llvm-nm", "llvm-ar")
    bald = str((args.bald or default_bald()).resolve())
    targets = [TARGETS[name] for name in args.arch.split(",")]
    modes = ["msvc"] + (["gnu"] if mingw_ld() else [])
    if len(modes) == 1:
        print("note: no GNU ld 2.44 for MinGW (scripts/build-gnu-ld.sh); MSVC-style links only")
    cases = findings = 0
    tally = {}
    for seed in seeds(args):
        rng = random.Random(seed)
        mode = rng.choice(modes)
        target = TARGETS["x64"] if mode == "gnu" else rng.choice(targets)
        if target not in targets:
            continue
        case = new_case(args.work / "init-order-pe", f"{seed}-{target.name}-{mode}")
        try:
            finding = fuzz_case(case, bald, rng, target, mode)
        except Failure as error:
            print(f"seed {seed} ({target.name} {mode}): harness: {error}", flush=True)
            findings += 1
            continue
        cases += 1
        tally[target.name, mode] = tally.get((target.name, mode), 0) + 1
        if finding:
            findings += 1
            print(f"seed {seed} ({target.name} {mode}): FINDING: {finding} (case in {case})", flush=True)
        else:
            for path in case.iterdir():
                path.unlink()
            case.rmdir()
    for (arch, mode), count in sorted(tally.items()):
        print(f"  {arch} {mode}: {count} cases")
    print(f"PE initializer order: {cases} cases, {findings} disagreeing or failing")
    return 1 if findings or not cases else 0


if __name__ == "__main__":
    sys.exit(main())
