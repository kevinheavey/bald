#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
# /// script
# requires-python = ">=3.13"
# dependencies = ["unicorn==2.1.4"]
# ///
"""Semantically fuzz PE implicit thread-local storage and TLS callbacks.

The PE counterpart of fuzz-tls-semantic.py. Units define `_Thread_local`
variables (native TLS: `.tls$` sections reached through `_tls_index` and
SECREL relocations) with random alignment and initial values, some zero,
read and write their own and other units' variables, and register TLS
callbacks in `.CRT$XL*` under random suffixes. The program brings its own
tlssup: `_tls_used` (the TLS directory), `.tls`/`.tls$ZZZ` bounds and
`.CRT$XLA`/`.CRT$XLZ` markers, so the linker's grouping of all of them is
under test. Some units are archive members, loaded only when named.

Run under scripts/pe-emulate.py, the callbacks log on attach (before the
entry point) and print on detach (after it); the program prints that log,
every variable, the results of a sequence of reads and writes, and every
variable again. A model predicts the output, and every variable must sit at
an address its alignment divides. Each case links MSVC style (the pinned
lld-link against bald as lld-link, x64 or ARM64) or MinGW style (GNU ld 2.44
against bald as ld, x64, when built); the reference must match the model
before bald's image is compared with it. The emulator runs one thread; on
Windows, --native runs the images there instead, and the program then starts
a second thread that must see its own copy of every variable, as the callbacks
leave it on attaching that thread, repeat the sequence, and leave the first
thread's copies alone. The callbacks also log on the thread's attach and
detach, so the exit status counts each of them three times.

Usage: uv run --script scripts/fuzz-tls-semantic-pe.py [seconds] [seed] [--seeds N] [--bald PATH]
           [--arch x64,arm64] [--native] [--work DIR]

Exits 1 when any case disagrees; those cases stay in --work.
"""

import argparse
import json
import os
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fuzz_probes import common_arguments, default_bald, new_case, require_tools, resolve_seed, seeds  # noqa: E402
from pe_fuzz_support import (  # noqa: E402
    KERNEL32, TARGETS, WRITE_PROLOGUE, Failure, archive, compile_c, execute, kernel32, link, link_gnu, mingw_ld,
    symbols)

# What a native run's second thread needs (DWORD is unsigned long here).
THREADS = """__declspec(dllimport) void *__stdcall CreateThread(void *, unsigned long long,
    unsigned long (__stdcall *)(void *), void *, unsigned long, unsigned long *);
__declspec(dllimport) unsigned long __stdcall WaitForSingleObject(void *, unsigned long);
"""
SUFFIXES = ("B", "L", "M", "T", "U", "U", "UA", "U1", "Y")
TLSSUP = [
    # A byte at each bound, as the CRT's tlssup gives them.
    '.section .tls,\\"dw\\"', ".globl _tls_start", "_tls_start: .byte 0",
    '.section .tls$ZZZ,\\"dw\\"', ".globl _tls_end", "_tls_end: .byte 0",
    ".data", ".globl _tls_index", ".p2align 2", "_tls_index: .long 0",
    '.section .CRT$XLA,\\"dr\\"', ".p2align 3", ".globl __xl_a", "__xl_a: .quad 0",
    '.section .CRT$XLZ,\\"dr\\"', ".p2align 3", ".globl __xl_z", "__xl_z: .quad 0",
    '.section .rdata$T,\\"dr\\"', ".p2align 3", ".globl _tls_used",
    "_tls_used: .quad _tls_start, _tls_end, _tls_index, __xl_a+8", ".long 0, 0",
]


def wrap(value):
    return (value + 2**31) % 2**32 - 2**31


def unit_source(unit, variables, externs, touch, callbacks):
    lines = [WRITE_PROLOGUE, "extern int log_[]; extern int log_n;"]
    for variable in variables:
        lines.append(f"_Thread_local int t_{variable['id']} __attribute__((aligned({variable['align']}))) = "
                     f"{variable['init']};")
    lines += [f"extern _Thread_local int t_{index};" for index in externs]
    body = []
    for index, operation in touch["operations"]:
        body.append(f"t_{index} = t_{index} * 3 + k;" if operation == "scale" else f"t_{index} += k;")
    total = " + ".join(f"t_{index}" for index, _operation in touch["operations"]) or "0"
    lines.append(f"int u{unit}_touch(int k) {{ {' '.join(body)} return {total}; }}")
    own = variables[0]["id"]
    asm = []
    for section in callbacks:
        asm += [f'.section .CRT$XL{section["suffix"]},\\"dr\\"', ".p2align 3"]
        for entry in section["entries"]:
            lines.append(f"void __stdcall {entry['function']}(void *module, unsigned long reason, void *reserved) {{"
                         f" if (reason) {{ log_[log_n++] = {entry['id']}; t_{own} += 2; }}"
                         f" else put_number(-{entry['id']}); }}")
            asm.append(f".quad {entry['function']}")
    if asm:
        lines.append('__asm__("' + "\\n".join(asm) + '\\n");')
    return "\n".join(lines) + "\n"


def entry_source(variables, touches, native):
    show = [f"  put_number(t_{variable['id']});" for variable in variables]
    sequence = [*show, *(f"  put_number(u{unit}_touch({k}));" for unit, k in touches), *show]
    lines = [WRITE_PROLOGUE, *([THREADS] if native else []), "int log_[256]; int log_n;",
             *(f"extern _Thread_local int t_{variable['id']};" for variable in variables),
             *(f"int u{unit}_touch(int);" for unit in sorted({unit for unit, _k in touches}))]
    if native:
        lines.append("static unsigned long __stdcall worker(void *);")
    lines += ["void mainCRTStartup(void) {", "  for (int i = 0; i < log_n; i++) put_number(log_[i]);",
              '  put("| ", 2);', *sequence]
    if native:
        # The first thread's copies, after the second thread's run, are its own.
        lines += ['  put("| ", 2);', "  WaitForSingleObject(CreateThread(0, 0, worker, 0, 0, 0), 0xffffffff);",
                  '  put("| ", 2);', *show]
    lines += ["  ExitProcess(log_n);", "}"]
    if native:
        # After the entry point, so the object names the archive members'
        # functions in the same order as an emulated run's.
        lines += ["static unsigned long __stdcall worker(void *unused) {", *sequence, "  return 0;", "}"]
    lines += ['__asm__("' + "\\n".join(TLSSUP) + '\\n");']
    return "\n".join(lines) + "\n"


def generate(case, rng, target, mode, native):
    count = rng.randint(2, 5)
    archived = {unit for unit in range(count) if rng.random() < 0.35}
    if len(archived) == count:
        archived.remove(rng.randrange(count))
    direct = [unit for unit in range(count) if unit not in archived]
    variables, next_id = [], 0
    for unit in range(count):
        own = []
        for _ in range(rng.randint(1, 3)):
            own.append({"id": next_id, "unit": unit, "align": rng.choice((4, 4, 8, 16, 32, 64)),
                        "init": rng.choice((0, 0, 1, 2, 5, 9))})
            next_id += 1
        variables.append(own)
    direct_ids = [variable["id"] for unit in direct for variable in variables[unit]]
    touches_of, externs_of, callbacks_of = [], [], []
    for unit in range(count):
        # A unit reads and writes its own variables and those of units that
        # are always loaded, so naming a variable never extracts a member.
        reachable = [variable["id"] for variable in variables[unit]] + [i for i in direct_ids
                                                                        if i not in {v["id"] for v in variables[unit]}]
        chosen = rng.sample(reachable, rng.randint(1, min(3, len(reachable))))
        touches_of.append({"operations": [(index, rng.choice(("scale", "add"))) for index in chosen]})
        externs_of.append(sorted(index for index in chosen if index not in {v["id"] for v in variables[unit]}))
        sections = []
        for slot in range(rng.choice((0, 1, 1, 2))):
            suffix = rng.choice(SUFFIXES)
            entry = {"function": f"u{unit}_cb{slot}", "id": 100 * (unit + 1) + slot}
            existing = next((s for s in sections if s["suffix"] == suffix), None)
            if existing:
                existing["entries"].append(entry)
            else:
                sections.append({"suffix": suffix, "entries": [entry]})
        callbacks_of.append(sections)
        compile_c(case, target, f"unit-{unit}",
                  unit_source(unit, variables[unit], externs_of[unit], touches_of[unit], sections),
                  mingw=mode == "gnu")

    anchors = sorted(unit for unit in archived if rng.random() < 0.6)
    order = list(direct)
    rng.shuffle(order)
    loaded = order + anchors
    touches = [(rng.choice(sorted(direct) + anchors), rng.randint(1, 4)) for _ in range(rng.randint(2, 6))]
    for unit in anchors:
        if all(touched != unit for touched, _k in touches):
            touches.append((unit, 1))
    shown = sorted((variable for unit in loaded for variable in variables[unit]), key=lambda v: v["id"])
    compile_c(case, target, "entry", entry_source(shown, touches, native), mingw=mode == "gnu")

    # The model: attach callbacks, then the program, then detach callbacks.
    callbacks = []
    for position, unit in enumerate(loaded):
        for created, section in enumerate(callbacks_of[unit]):
            for slot, entry in enumerate(section["entries"]):
                callbacks.append(((section["suffix"], position, created, slot), entry["id"], unit))
    callbacks = [(identifier, unit) for _key, identifier, unit in sorted(callbacks)]
    state = {variable["id"]: variable["init"] for unit in loaded for variable in variables[unit]}
    printed = []
    for identifier, unit in callbacks:
        printed.append(identifier)
        state[variables[unit][0]["id"]] = wrap(state[variables[unit][0]["id"]] + 2)
    sequence = "".join(f"{state[variable['id']]} " for variable in shown)
    for unit, k in touches:
        for index, operation in touches_of[unit]["operations"]:
            state[index] = wrap(state[index] * 3 + k if operation == "scale" else state[index] + k)
        sequence += f"{wrap(sum(state[index] for index, _operation in touches_of[unit]['operations']))} "
    final = "".join(f"{state[variable['id']]} " for variable in shown)
    sequence += final
    text = "".join(f"{identifier} " for identifier in printed) + "| " + sequence
    logged = len(printed)
    if native:
        # A new thread's copies start as the image's, and its attach callbacks
        # move them as the process's moved the first thread's: the same run.
        text += "| " + sequence + "| " + final
        logged *= 3
    text += "".join(f"{-identifier} " for identifier, _unit in callbacks)

    objects = ["entry.obj", *(f"unit-{unit}.obj" for unit in order)]
    library = [archive(case, "units.a" if mode == "gnu" else "units.lib",
                       [f"unit-{unit}.obj" for unit in sorted(archived)], gnu=mode == "gnu")] if archived else []
    gc = rng.random() < 0.5
    if mode == "gnu":
        # GNU ld 2.44 collects an unreferenced _tls_used and still points the
        # TLS directory at it; the MinGW CRT's references keep it, as -u does.
        arguments = [*(["--gc-sections"] if gc else []), "-u", "_tls_used", *objects, *library,
                     kernel32(case, target, KERNEL32)]
    else:
        imports = KERNEL32 + (("CreateThread", "WaitForSingleObject") if native else ())
        arguments = ["/opt:ref" if gc else "/opt:noref", *objects, *library, kernel32(case, target, imports)]
    alignments = {f"t_{variable['id']}": variable["align"] for variable in shown}
    manifest = {"arch": target.name, "mode": mode, "gc": gc, "variables": variables, "archived": sorted(archived),
                "anchors": anchors, "order": order, "touches": touches, "touch_operations": touches_of,
                "callbacks": callbacks_of, "expected": text, "arguments": arguments}
    (case / "manifest.json").write_text(json.dumps(manifest, indent=1) + "\n")
    return arguments, (logged, None, text), alignments


def misaligned(case, image, alignments):
    found = symbols(case, image, r"t_\d+")
    missing = sorted(set(alignments) - set(found))
    if missing:
        return f"no symbol for {missing}"
    wrong = sorted(f"{name}@{found[name]:#x} (align {align})" for name, align in alignments.items()
                   if found[name] % align)
    return f"misaligned {wrong}" if wrong else None


def archive_order(ran, want, anchors):
    """The reference's run as the expectation, if it differs from the model's
    only in the order of archive members' callbacks; otherwise None. Which of
    two members a link extracts first (lld-link stores them reversed) is the
    reference's to say, and callbacks commute: each moves its own variable."""
    if ran[:2] != want[:2]:
        return None
    got, model = ran[2].split("| ", 1), want[2].split("| ", 1)
    if len(got) != 2 or len(model) != 2:
        return None
    attached, expected = got[0].split(), model[0].split()
    rest, expected_rest = got[1].split(), model[1].split()
    detached = [str(-int(identifier)) for identifier in attached]
    if (sorted(attached) != sorted(expected) or len(rest) != len(expected_rest)
            or rest[len(rest) - len(detached):] != detached
            or rest[:len(rest) - len(detached)] != expected_rest[:len(rest) - len(detached)]):
        return None
    moved = {identifier for identifier, model_id in zip(attached, expected) if identifier != model_id}
    return ran if all(int(identifier) // 100 - 1 in anchors for identifier in moved) else None


def fuzz_case(case, bald, rng, target, mode, native):
    """What differs between bald and the reference, or None."""
    arguments, want, alignments = generate(case, rng, target, mode, native)
    if mode == "gnu":
        reference, candidate = link_gnu(case, "gnu", "ref.exe", arguments), link_gnu(case, bald, "bald.exe", arguments)
    else:
        reference = link(case, "lld", "ref.exe", arguments, target)
        candidate = link(case, bald, "bald.exe", arguments, target)
    if reference.returncode:
        raise Failure(f"the reference rejected the case: {reference.stderr.strip()[:300]}")
    ran = execute(case, "ref.exe", output=True, native=native)
    if ran != want:
        anchors = json.loads((case / "manifest.json").read_text())["anchors"]
        want = archive_order(ran, want, anchors) or want
    if ran != want:
        raise Failure(f"the reference printed {ran}, the model {want}")
    problem = misaligned(case, "ref.exe", alignments)
    if problem:
        raise Failure(f"the reference: {problem}")
    if candidate.returncode:
        return f"bald rejected the link: {candidate.stderr.strip()[:300]}"
    ran = execute(case, "bald.exe", output=True, native=native)
    if ran != want:
        return f"bald printed {ran[2]!r} (exit {ran[0]}, fault {ran[1]}), the reference {want[2]!r}"
    problem = misaligned(case, "bald.exe", alignments)
    return f"bald: {problem}" if problem else None


def main():
    parser = common_arguments(argparse.ArgumentParser(description=__doc__.split("\n\n")[0]))
    parser.add_argument("--arch", default="x64,arm64", help="comma-separated: x64, arm64")
    parser.add_argument("--native", action="store_true",
                        help="Windows: run the images there, with a second thread, instead of emulating them")
    args = resolve_seed(parser.parse_args())
    if args.native and os.name != "nt":
        raise SystemExit("--native runs the images: it needs Windows")
    require_tools("clang", "llvm-nm", "llvm-ar")
    bald = str((args.bald or default_bald()).resolve())
    targets = [TARGETS[name] for name in args.arch.split(",")]
    # GNU ld 2.44 for MinGW is built for Linux hosts only.
    modes = ["msvc"] + (["gnu"] if mingw_ld() and not args.native else [])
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
        case = new_case(args.work / "tls-semantic-pe", f"{seed}-{target.name}-{mode}")
        try:
            finding = fuzz_case(case, bald, rng, target, mode, args.native)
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
    print(f"PE thread-local storage: {cases} cases, {findings} disagreeing or failing")
    return 1 if findings or not cases else 0


if __name__ == "__main__":
    sys.exit(main())
