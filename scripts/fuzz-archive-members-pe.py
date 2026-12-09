#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Differentially fuzz which archive members a PE link loads.

Bald may load archive members in its own order (clanker-docs/
output-order-policy.md), but it must load the same ones lld-link does. Each
case builds two to five libraries whose members define and reference a
handful of symbols, often the same symbol in several libraries, and name
one another with /DEFAULTLIB directives, as the CRT's libraries do. Objects
on the command line reference some symbols and name some libraries. The
link is a DLL without an entry point, an executable with an explicit
/ENTRY or one whose entry lld-link infers from the main functions inputs
and libraries define, unresolved symbols forced and, in half the cases,
duplicate ones; the others compare only links lld-link accepts.

The pinned lld-link and bald, run as lld-link, must load the same archive
members. Each member also defines a marker of its own, so a loaded member
shows in the /map even when every symbol it shares with another loaded
member binds to that one: with /force:multiple the first definition loaded
wins, and load order may differ.

Usage: uv run --script scripts/fuzz-archive-members-pe.py [seconds] [seed] [--seeds N] [--bald PATH] [--work DIR]

Exits 1 when any case disagrees; those cases stay in --work.
"""

import argparse
import random
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fuzz_probes import common_arguments, default_bald, new_case, reference_lld, require_tools, resolve_seed, seeds  # noqa: E402
from pe_fuzz_support import TARGETS, Failure, archive, assemble, run  # noqa: E402

MARKER = re.compile(r"\s(member_m\d+_\d+)\s")


def source(defines, references, libraries):
    lines = []
    if libraries:
        lines += ['.section .drectve,"yn"', '.ascii " ' + " ".join(f"/DEFAULTLIB:{name}" for name in libraries) + '"']
    lines.append(".text")
    for name in defines:
        lines += [f".globl {name}", f"{name}:", "  retq"]
    if references:
        lines += [".data", *(f".quad {name}" for name in references)]
    return "\n".join(lines) + "\n"


MAINS = ["main", "wmain", "WinMain", "wWinMain"]
STARTUPS = ["mainCRTStartup", "wmainCRTStartup", "WinMainCRTStartup", "wWinMainCRTStartup"]


def generate(case, rng):
    target = TARGETS["x64"]
    count = rng.randint(2, 5)
    names = [f"s{index}" for index in range(rng.randint(4, 12))]
    roll = rng.random()
    # An executable whose entry lld-link infers from the main functions any
    # input or library defines, and whose startup routines libraries supply.
    inferred = roll >= 0.7
    if inferred:
        names += rng.sample(MAINS, rng.randint(1, 4))
        # The last library is the CRT: one startup routine per member, each
        # calling its main function, named like any other library.
        startups = [
            assemble(case, target, f"m{count}_{index}", source([startup, f"member_m{count}_{index}"], [main], []))
            for index, (startup, main) in enumerate(zip(STARTUPS, MAINS))
        ]
        archive(case, f"lib{count}.lib", startups)

    def libraries(most):
        known = count + inferred
        return [f"lib{index}.lib" for index in rng.sample(range(known), rng.randint(0, min(most, known)))]

    for library in range(count):
        members = []
        for member in range(rng.randint(1, 4)):
            defines = rng.sample(names, rng.randint(1, 2))
            references = [name for name in rng.sample(names, rng.randint(0, 2)) if name not in defines]
            named = libraries(2) if rng.random() < 0.5 else []
            stem = f"m{library}_{member}"
            members.append(assemble(case, target, stem, source([*defines, f"member_{stem}"], references, named)))
        archive(case, f"lib{library}.lib", members)
    objects = []
    for index in range(rng.randint(1, 3)):
        named = [f"lib{library}.lib" for library in rng.sample(range(count), rng.randint(1, min(3, count)))]
        if inferred and index == 0 and rng.random() < 0.5:
            named.append(f"lib{count}.lib")
        objects.append(assemble(case, target, f"o{index}", source([f"own{index}"], rng.sample(names, rng.randint(1, 3)),
                                                                  named)))
    if inferred:
        image = rng.choice([["/subsystem:console"], ["/subsystem:windows"], []])
    else:
        image = ["/dll", "/noentry"] if roll < 0.5 else ["/entry:own0", "/subsystem:console"]
    # Without /force:multiple, Bald may accept a duplicate lld-link reports
    # (LLD #31950): only links lld-link accepts are compared then.
    force = ["/force:multiple"] if rng.random() < 0.5 else []
    return [*image, "/machine:x64", "/force:unresolved", *force, "/opt:noref", *objects]


def members(case, linker, arguments):
    command = [str(reference_lld("lld-link"))] if linker == "lld" else [linker, "-flavor", "link", "--no-fork"]
    label = "lld" if linker == "lld" else "bald"
    result = run([*command, *arguments, f"/out:{label}.dll", f"/map:{label}.map"], case, check=False)
    # An access violation on Windows, a signal (SIGSEGV) elsewhere.
    if result.returncode == 0xC0000005 or result.returncode < 0:
        return None, "crashed"
    if result.returncode:
        return None, result.stderr.strip()
    return set(MARKER.findall((case / f"{label}.map").read_text())), None


def main():
    parser = common_arguments(argparse.ArgumentParser(description=__doc__.split("\n\n")[0]))
    args = resolve_seed(parser.parse_args())
    require_tools("clang")
    bald = str((args.bald or default_bald()).resolve())
    cases = findings = rejected = 0
    for seed in seeds(args):
        rng = random.Random(seed)
        case = new_case(args.work / "archive-members-pe", str(seed))
        try:
            arguments = generate(case, rng)
            reference, error = members(case, "lld", arguments)
            # Without a main function lld-link cannot infer a subsystem, and
            # it crashes when /force:unresolved leaves the entry undefined.
            if reference is None and ("/force:multiple" not in arguments and "duplicate symbol" in error
                                      or "subsystem must be defined" in error or error == "crashed"):
                rejected += 1
                for path in case.iterdir():
                    path.unlink()
                case.rmdir()
                continue
            if reference is None:
                raise Failure(f"lld-link rejected the case: {error[-300:]}")
        except Failure as error:
            print(f"seed {seed}: harness: {error}", flush=True)
            findings += 1
            continue
        cases += 1
        candidate, error = members(case, bald, arguments)
        if candidate != reference:
            findings += 1
            what = f"bald rejected the case: {error[-300:]}" if candidate is None else (
                f"only lld-link loads {sorted(reference - candidate)}, only bald {sorted(candidate - reference)}")
            print(f"seed {seed}: FINDING: {what} (case in {case})", flush=True)
            continue
        for path in case.iterdir():
            path.unlink()
        case.rmdir()
    print(f"PE archive members: {cases} cases ({rejected} more lld-link rejects), "
          f"{findings} disagreeing or failing")
    return 1 if findings or not cases else 0


if __name__ == "__main__":
    sys.exit(main())
