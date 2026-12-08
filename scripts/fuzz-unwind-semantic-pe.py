#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Semantically fuzz PE C++ exception tables through /OPT:REF and /OPT:ICF.

The PE counterpart of fuzz-unwind-semantic.py. A leaf throws one of several
types through a chain of frames across units (clang, MSVC C++ ABI,
-ffunction-sections), each of which catches that type, another one, or
nothing; identical try/catch twins give identical code folding something to
fold, tables included. Each case is linked plain, with /OPT:REF and with
/OPT:REF,ICF by the pinned lld-link and by bald as lld-link, x64 or ARM64.

Every image must pass scripts/pe_verify.py, and bald's exception data must
say what lld-link's says: for each .pdata entry, keyed by the function it
covers, the unwind information (x64 UNWIND_INFO, ARM64 .xdata header and
codes), its handler, and the __CxxFrameHandler3 FuncInfo the handler reads
(unwind map, try blocks, catch handlers with their type descriptors and
funclets, IP-to-state map), with every address read back as the symbols at
it in both images' COFF symbol tables.

On Linux the runtime (__CxxFrameHandler3, _CxxThrowException, the type_info
vtable) is a stub and nothing runs. On Windows, with the MSVC environment
loaded (scripts/windows-env.ps1), --native links the real static runtime
instead and also runs every image: its exit status must name the frame the
model says catches.

Usage: uv run --script scripts/fuzz-unwind-semantic-pe.py [seconds] [seed] [--seeds N] [--bald PATH]
           [--arch x64,arm64] [--native] [--work DIR]

Exits 1 when any case disagrees; those cases stay in --work.
"""

import argparse
import bisect
import json
import os
import random
import struct
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pe_verify  # noqa: E402
from fuzz_probes import common_arguments, default_bald, new_case, reference_lld, require_tools, resolve_seed, seeds  # noqa: E402
from pe_fuzz_support import TARGETS, Failure, assemble, run  # noqa: E402

TYPES = ("Alpha", "Beta", "Gamma")
TYPES_HEADER = "".join(f"struct {name} {{ int tag; }};\n" for name in TYPES)
VARIANTS = {"plain": ["/opt:noref", "/opt:noicf"], "gc": ["/opt:ref", "/opt:noicf"], "icf": ["/opt:ref", "/opt:icf"]}
STUBS = {
    "x64": ".text\n.globl __CxxFrameHandler3\n__CxxFrameHandler3: retq\n.globl _CxxThrowException\n"
           "_CxxThrowException: retq\n.globl ExitProcess\nExitProcess: retq\n",
    "arm64": ".text\n.globl __CxxFrameHandler3\n__CxxFrameHandler3: ret\n.globl _CxxThrowException\n"
             "_CxxThrowException: ret\n.globl ExitProcess\nExitProcess: ret\n",
}
TYPE_INFO_VTABLE = '.data\n.globl "??_7type_info@@6B@"\n"??_7type_info@@6B@": .quad 0\n'


def frame_source(frame, following, twins):
    body = f"return frame_{following}();" if following is not None else f"throw {frame['throws']}{{{frame['index']}}};"
    lines = [TYPES_HEADER, f"int frame_{following}(void);" if following is not None else "", 'extern "C" int quiet(int);']
    if frame["catches"]:
        lines.append(f"int frame_{frame['index']}(void) {{ try {{ {body} }} "
                     f"catch (const {frame['catches']} &) {{ return {frame['index']} + 1; }} }}")
    else:
        lines.append(f"int frame_{frame['index']}(void) {{ {body} }}")
    # Identical twins: same code, same tables; ICF folds them, tables and all.
    for twin in twins:
        lines.append(f"int {twin}(void) {{ try {{ return quiet({frame['index']}); }} "
                     f"catch (const Alpha &) {{ return 7; }} }}")
    return "\n".join(line for line in lines if line) + "\n"


def entry_source(twins, native):
    lines = [TYPES_HEADER, "int frame_0(void);", *(f"int {twin}(void);" for twin in twins),
             'extern "C" int quiet(int value) { return value; }']
    calls = " + ".join(f"{twin}()" for twin in twins) or "0"
    run_chain = ("int caught; try { caught = frame_0(); } catch (...) { caught = 200; } "
                 f"volatile int twins = {calls}; (void)twins;")
    if native:
        lines.append(f"int main(void) {{ {run_chain} return caught; }}")
    else:
        lines += ['extern "C" __declspec(dllimport) void __stdcall ExitProcess(unsigned);',
                  f'extern "C" void mainCRTStartup(void) {{ {run_chain} ExitProcess(caught); }}']
    return "\n".join(lines) + "\n"


def generate(case, rng, target, native):
    depth = rng.randint(2, 5)
    thrown = rng.choice(TYPES)
    frames = []
    for index in range(depth):
        choices = (None, rng.choice(TYPES)) if index == depth - 1 else (None, thrown, rng.choice(TYPES))
        frames.append({"index": index, "catches": rng.choice(choices), "throws": thrown})
    winner = next((frame["index"] for frame in reversed(frames) if frame["catches"] == thrown), None)
    expected = 200 if winner is None else winner + 1
    twins = []
    objects = []
    for frame in frames:
        following = frame["index"] + 1 if frame["index"] + 1 < depth else None
        own = [f"twin_{frame['index']}_{side}" for side in "ab"] if rng.random() < 0.6 else []
        twins += own
        (case / f"f{frame['index']}.cc").write_text(frame_source(frame, following, own))
        objects.append(f"f{frame['index']}")
    (case / "main.cc").write_text(entry_source(twins, native))
    objects.append("main")
    for stem in objects:
        run(["clang++", f"--target={target.triple}", "-O1", "-fexceptions", "-fcxx-exceptions", "-ffunction-sections",
             "-fdata-sections", "-c", f"{stem}.cc", "-o", f"{stem}.obj"], case)
    inputs = [f"{stem}.obj" for stem in objects]
    if not native:
        inputs.append(assemble(case, target, "runtime", STUBS[target.name] + TYPE_INFO_VTABLE))
    manifest = {"arch": target.name, "frames": frames, "thrown": thrown, "winner": winner, "expected": expected,
                "twins": twins, "inputs": inputs}
    (case / "manifest.json").write_text(json.dumps(manifest, indent=1) + "\n")
    return inputs, expected


def link(case, linker, out, flags, inputs, target, native):
    command = [str(reference_lld("lld-link"))] if linker == "lld" else [linker, "-flavor", "link", "--no-fork"]
    runtime = (["/defaultlib:libcmt", "/defaultlib:libvcruntime", "/defaultlib:libucrt", "/defaultlib:kernel32"]
               if native else ["/nodefaultlib", "/entry:mainCRTStartup"])
    return run([*command, f"/machine:{target.machine}", "/subsystem:console", "/debug:symtab", "/incremental:no",
                *runtime, *flags, f"/out:{out}", *inputs], case, check=False)


class Tables:
    """The exception data of one image, read back as symbol names."""

    def __init__(self, path, names):
        data = path.read_bytes()
        self.image = pe_verify.Image(data)
        self.checker = pe_verify.Checker(self.image)
        listing = run(["llvm-nm", "--defined-only", path.name], path.parent).stdout
        base = self.image.image_base
        by_address = {}
        for line in listing.splitlines():
            parts = line.split(maxsplit=2)
            if len(parts) == 3 and parts[2] in names:
                by_address.setdefault(int(parts[0], 16) - base, []).append(parts[2])
        self.addresses = sorted(by_address)
        self.names = {rva: "/".join(sorted(group)) for rva, group in by_address.items()}

    def symbol(self, rva):
        """`names+offset` for an RVA: the symbols at or before it, both images having them."""
        if not rva:
            return "0"
        at = bisect.bisect_right(self.addresses, rva) - 1
        if at < 0:
            return f"?{rva:#x}"
        start = self.addresses[at]
        return self.names[start] + (f"+{rva - start:#x}" if rva != start else "")

    def u32s(self, rva, count):
        raw = self.checker.read(rva, 4 * count)
        if raw is None:
            raise ValueError(f"{rva:#x} is not in a section")
        return struct.unpack(f"<{count}I", raw)

    def func_info(self, rva):
        magic, states, unwind, tries, try_map, entries, ip_map, unwind_help, es_types, flags = self.u32s(rva, 10)
        described = {"magic": hex(magic), "states": states, "unwind_help": unwind_help, "es_types": es_types,
                     "flags": flags, "unwind_map": [], "try_blocks": [], "ip_to_state": []}
        for i in range(states):
            to_state, action = self.u32s(unwind + 8 * i, 2)
            described["unwind_map"].append((struct.unpack("<i", struct.pack("<I", to_state))[0], self.symbol(action)))
        for i in range(tries):
            low, high, catch_high, catches, handlers = self.u32s(try_map + 20 * i, 5)
            block = {"low": low, "high": high, "catch_high": catch_high, "handlers": []}
            for j in range(catches):
                adjectives, type_descriptor, catch_object, handler, frame = self.u32s(handlers + 20 * j, 5)
                block["handlers"].append((adjectives, self.symbol(type_descriptor), catch_object,
                                          self.symbol(handler), frame))
            described["try_blocks"].append(block)
        for i in range(entries):
            ip, state = self.u32s(ip_map + 8 * i, 2)
            described["ip_to_state"].append((self.symbol(ip), struct.unpack("<i", struct.pack("<I", state))[0]))
        return described

    def entries(self):
        """{function: description} for every .pdata entry."""
        rva, size = self.image.directory(pe_verify.EXCEPTION)
        found = {}
        if self.image.machine == pe_verify.AMD64:
            for i in range(size // 12):
                begin, end, unwind = self.u32s(rva + 12 * i, 3)
                # A length, not the symbol at the end: what follows a function
                # is layout, which the real runtime's archive members leave open.
                found[self.symbol(begin)] = {"length": end - begin, **self.x64_unwind(unwind)}
        else:
            for i in range(size // 8):
                begin, word = self.u32s(rva + 8 * i, 2)
                found[self.symbol(begin)] = ({"packed": hex(word)} if word & 3 else self.arm64_unwind(word))
        return found

    def handler(self, at):
        handler, data = self.u32s(at, 2)
        described = {"handler": self.symbol(handler)}
        if self.symbol(handler).startswith("__CxxFrameHandler3"):
            described["func_info"] = self.func_info(data)
        return described

    def x64_unwind(self, rva):
        header = self.checker.read(rva, 4)
        flags, codes = header[0] >> 3, header[2]
        body = self.checker.read(rva, 4 + 2 * codes)
        described = {"header": body.hex()}
        at = rva + 4 + 2 * (codes + (codes & 1))
        if flags & 4:
            begin, end, unwind = self.u32s(at, 3)
            described["chained"] = (self.symbol(begin), self.symbol(end), self.x64_unwind(unwind))
        elif flags & 3:
            described.update(self.handler(at))
        return described

    def arm64_unwind(self, rva):
        first, = self.u32s(rva, 1)
        epilogs, words, exception = first >> 22 & 0x1F, first >> 27, first >> 20 & 1
        at = rva + 4
        if not epilogs and not words:
            extended, = self.u32s(at, 1)
            epilogs, words = extended & 0xFFFF, extended >> 16 & 0xFF
            at += 4
        if not first >> 21 & 1:
            at += 4 * epilogs
        at += 4 * words
        described = {"header": self.checker.read(rva, at - rva).hex()}
        if exception:
            described.update(self.handler(at))
        return described


def compare(case, images, inputs):
    """What differs between the images' exception data for the case's own
    functions, or None. The MSVC runtime's archive members are another
    matter: which copy of a duplicate function a link keeps follows the order
    it extracts them in, a difference of its own (see the GNU-mode notes)."""
    own = {line.split(maxsplit=2)[2] for line in run(["llvm-nm", "--defined-only", *inputs], case).stdout.splitlines()
           if len(line.split(maxsplit=2)) == 3}
    listings = {label: run(["llvm-nm", "--defined-only", image], case).stdout for label, image in images.items()}
    common = set.intersection(*({line.split(maxsplit=2)[2] for line in listing.splitlines()
                                 if len(line.split(maxsplit=2)) == 3} for listing in listings.values()))
    tables = {label: Tables(case / image, common).entries() for label, image in images.items()}
    reference, candidate = tables["lld"], tables["bald"]
    for function in sorted(set(reference) | set(candidate)):
        if not own.intersection(function.split("+")[0].split("/")):
            continue
        if reference.get(function) != candidate.get(function):
            return (f"exception data for {function}: lld-link {json.dumps(reference.get(function))[:400]}, "
                    f"bald {json.dumps(candidate.get(function))[:400]}")
    return None


def fuzz_case(case, bald, rng, target, native):
    inputs, expected = generate(case, rng, target, native)
    for variant, flags in VARIANTS.items():
        images = {}
        for label, linker in (("lld", "lld"), ("bald", bald)):
            out = f"{label}-{variant}.exe"
            result = link(case, linker, out, flags, inputs, target, native)
            if result.returncode:
                if label == "lld":
                    raise Failure(f"lld-link rejected the {variant} link: {result.stderr.strip()[:300]}")
                return f"bald rejected the {variant} link: {result.stderr.strip()[:300]}"
            problems = pe_verify.check(str(case / out))
            if problems:
                if label == "lld":
                    raise Failure(f"lld-link's {variant} image breaks {problems[:3]}")
                return f"bald's {variant} image breaks {problems[:3]}"
            if native:
                status = subprocess.run([str(case / out)], cwd=case, capture_output=True, timeout=30).returncode
                if status != expected:
                    if label == "lld":
                        raise Failure(f"lld-link's {variant} image exited {status}, the model {expected}")
                    return f"bald's {variant} image exited {status}, the model {expected}"
            images[label] = out
        difference = compare(case, images, inputs)
        if difference:
            return f"{variant}: {difference}"
    return None


def main():
    parser = common_arguments(argparse.ArgumentParser(description=__doc__.split("\n\n")[0]))
    parser.add_argument("--arch", default="x64,arm64", help="comma-separated: x64, arm64")
    parser.add_argument("--native", action="store_true",
                        help="Windows: link the MSVC static runtime and run every image")
    args = resolve_seed(parser.parse_args())
    if args.native and os.name != "nt":
        raise SystemExit("--native runs the images: it needs Windows and its MSVC environment")
    require_tools("clang++", "llvm-nm")
    bald = str((args.bald or default_bald()).resolve())
    targets = [TARGETS[name] for name in args.arch.split(",")]
    cases = findings = 0
    for seed in seeds(args):
        rng = random.Random(seed)
        target = rng.choice(targets)
        case = new_case(args.work / "unwind-semantic-pe", f"{seed}-{target.name}")
        try:
            finding = fuzz_case(case, bald, rng, target, args.native)
        except (Failure, ValueError) as error:
            print(f"seed {seed} ({target.name}): harness: {error}", flush=True)
            findings += 1
            continue
        cases += 1
        if finding:
            findings += 1
            print(f"seed {seed} ({target.name}): FINDING: {finding} (case in {case})", flush=True)
        else:
            for path in case.iterdir():
                path.unlink()
            case.rmdir()
    how = "linked and run" if args.native else "linked; exception data compared (nothing runs off Windows)"
    print(f"PE C++ exception tables: {cases} cases {how}, {findings} disagreeing or failing")
    return 1 if findings or not cases else 0


if __name__ == "__main__":
    sys.exit(main())
