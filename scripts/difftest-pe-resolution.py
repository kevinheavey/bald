#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Differential fuzzing of PE/COFF symbol resolution against the reference linkers.

Each seed writes 2-6 objects that disagree about a few names (strong, weak,
COMDAT, common and absolute definitions, weak references), puts some in
libraries, adds random options, and links them with Bald and a reference:

    msvc      x64, i386 and ARM64 objects, against the pinned lld-link
    gnu       x64 and i386 MinGW objects, against GNU ld
    arm64ec   x64 and ARM64EC objects in one image, with functions defined
              for either and their entry thunks, against lld-link
    lto       full-LTO, ThinLTO and native objects, against lld-link
    relink-msvc, relink-gnu
              edits those objects, up to what they define, across a chain of
              incremental relinks, each compared with Bald's own full link

The two links must agree on success and on what each use of a name reaches,
through its address, RVA and section-relative relocations, and which
definitions every section holds (LTO: what each name reaches and the
exports). fuzz-weak-resolution-pe covers weak externals no assembler spells.

    difftest-pe-resolution.py [--mode MODE] [--seeds A-B] [--jobs N] [--work DIR] [--bald PATH] [--clang PATH]
    difftest-pe-resolution.py --mode MODE --reduce SEED --work DIR

Without --mode every mode runs. Findings stay in WORK/MODE/seed-N, with the
commands in `log`; agreeing cases are removed. A seed gives the same case
again. --reduce shrinks a copy of a kept finding (not a relink's) while it still
disagrees. Modes whose tools are missing are skipped: clang and llvm-ar
throughout, GNU as and ld for MinGW in the gnu modes, and libLTO for lto.

The generated cases leave out inputs on which the linkers are known to
differ by choice (clanker-docs/compatibility.md) or lld-link's LTO contradicts
its own native links: an absolute beside a common, strong IR COMDATs, weak IR
aliases, a weak IR definition beside another, and /alternatename on a weak
IR reference.
"""
import argparse
import json
import os
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pe_resolution_cases as cases
from reference_lld import reference_lld

ROOT = Path(__file__).resolve().parent.parent
MODES = ["msvc", "gnu", "arm64ec", "lto", "relink-msvc", "relink-gnu"]
RELINKS = 8


class Failed(Exception):
    """A tool rejected a generated input."""


def run(command, d, cache="0"):
    try:
        return subprocess.run([str(part) for part in command], cwd=d, capture_output=True, text=True, timeout=60,
                              errors="replace", env={**os.environ, "BALD_CACHE": str(cache), "LC_ALL": "C"})
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(command, None, "", "timed out")


class Image:
    """What a linked image shows of the definitions it kept."""

    def __init__(self, path, names):
        self.data = data = path.read_bytes()
        pe = struct.unpack_from("<I", data, 60)[0]
        count, optional_size = struct.unpack_from("<H", data, pe + 6)[0], struct.unpack_from("<H", data, pe + 20)[0]
        self.wide = struct.unpack_from("<H", data, pe + 24)[0] == 0x20B
        self.base = struct.unpack_from("<Q" if self.wide else "<I", data, pe + (48 if self.wide else 52))[0]
        self.export_rva, export_size = struct.unpack_from("<II", data, pe + (136 if self.wide else 120))
        self.sections = []
        for at in range(pe + 24 + optional_size, pe + 24 + optional_size + 40 * count, 40):
            name = data[at:at + 8].rstrip(b"\0").decode("latin1")
            size, rva, raw_size, raw = struct.unpack_from("<IIII", data, at + 8)
            self.sections.append((name, rva, size, raw_size, raw))
        self.exports = self.read_exports() if export_size else []
        self.names = names

    def read(self, rva, length):
        """The section holding `rva` and its bytes there, or None."""
        for name, start, size, raw_size, raw in self.sections:
            if start <= rva < start + max(size, 1):
                offset = rva - start
                stored = self.data[raw + offset:raw + min(offset + length, raw_size)] if offset < raw_size else b""
                return name, stored.ljust(length, b"\0")
        return None

    def describe(self, address):
        """What `address` holds: a definition's word, zeros, or neither."""
        found = self.read(address - self.base, 5) if address >= self.base else None
        if found is None:
            # gas adds a weak definition's offset twice, which can pass the
            # end of its section into the page's padding.
            page = (address - self.base) & ~0xFFF
            near = [name for name, start, size, *_ in self.sections if start <= page < start + size]
            return (near[0], "other") if address >= self.base and near else ("absolute", hex(address))
        name, data = found
        if name == ".text":
            # A relink leaves a jump where code it moved was.
            moved = self.jump_target(address, data)
            if moved is not None:
                return self.describe(moved)
        # An LTO function's body is `mov eax, word`.
        word = struct.unpack("<I", data[1:] if data[0] == 0xB8 else data[:4])[0]
        return name, hex(word) if word >> 16 == cases.ID >> 16 else "zero" if word == 0 else "other"

    @staticmethod
    def jump_target(address, code):
        """Where the x86 or ARM64 jump `code` at `address` goes, if it is one."""
        word = struct.unpack("<I", code[:4])[0]
        if code[0] == 0xE9:
            return address + 5 + struct.unpack("<i", code[1:5])[0]
        if word >> 26 == 5:
            return address + 4 * ((word & 0x3FFFFFF) - (word >> 25 & 1) * 0x4000000)
        return None

    def section_bytes(self, prefix):
        return b"".join(self.data[raw:raw + min(size, raw_size)]
                        for name, _, size, raw_size, raw in self.sections if name.startswith(prefix))

    def rows(self):
        """Each `.tab` row: its name, what that reached, and any relocation
        that disagrees with the address about it."""
        found, table = [], self.section_bytes(".tab")
        for at in range(0, len(table) - cases.ROW_BYTES + 1, 8):
            tag, relative, address, rva, section, _, offset, _ = struct.unpack_from("<IIQIHHII", table, at)
            if tag >> 16 != cases.ROW >> 16:
                continue
            row = [self.names[tag & 0xFF], *self.describe(address)]
            if row[1] != "absolute" and relative:
                if rva != address - self.base:
                    row.append(f"RVA {rva:#x} for {address:#x}")
                if section and self.sections[section - 1][1] + offset != rva:
                    row.append(f"section {section} offset {offset:#x} for {address:#x}")
            word = int(row[2], 16) if row[2].startswith("0xc0de") else 0
            if word % cases.IDS_PER_OBJECT >= cases.EC_BODY:
                # The offset of an ARM64EC function's entry thunk precedes it.
                before = self.read(address - self.base - 4, 4)
                thunk = struct.unpack("<I", before[1])[0] if before else 0
                row.append(("thunk", thunk & 3, *self.describe(self.base + (thunk & ~3))) if thunk else "no thunk")
            found.append(tuple(row))
        return found

    def ir_rows(self):
        found, table = [], self.section_bytes(".tab")
        word, size = ("<Q", 8) if self.wide else ("<I", 4)
        for at in range(0, len(table) - 2 * size + 1, size):
            tag = struct.unpack_from(word, table, at)[0]
            if tag >> 16 != cases.ROW >> 16:
                continue
            address, name = struct.unpack_from(word, table, at + size)[0], self.names[tag & 0xFF]
            if tag & 0x100:
                slot = self.read(address - self.base, size) if address >= self.base else None
                address, name = struct.unpack(word, slot[1])[0] if slot else 0, f"__imp_{name}"
            found.append((name, *self.describe(address)[-1:]))
        return found

    def definitions(self, ordered):
        """The definitions each section holds. Where one object's sections go
        relative to each other is each linker's choice, so its run is sorted."""
        found = {}
        for name, _, size, raw_size, raw in self.sections:
            if name.startswith(".tab"):
                continue
            data = self.data[raw:raw + min(size, raw_size)]
            # A word below the first object's is a COMDAT's shared contents.
            words = [word for word, in struct.iter_unpack("<I", data[:len(data) & ~3])
                     if word >> 16 == cases.ID >> 16 and word & 0xFFFF >= cases.IDS_PER_OBJECT]
            runs = []
            for word in words:
                if runs and word // cases.IDS_PER_OBJECT == runs[-1][-1] // cases.IDS_PER_OBJECT:
                    runs[-1].append(word)
                else:
                    runs.append([word])
            if words:
                kept = [word for each in runs for word in sorted(each)] if ordered else sorted(words)
                found["long name" if name.startswith("/") else name] = [hex(word) for word in kept]
        return found

    def read_exports(self):
        names, functions, name_table, ordinals = struct.unpack_from("<IIII", self.read(self.export_rva, 40)[1], 24)
        found = []
        for at in range(names):
            name = struct.unpack("<I", self.read(name_table + 4 * at, 4)[1])[0]
            ordinal = struct.unpack("<H", self.read(ordinals + 2 * at, 2)[1])[0]
            function = struct.unpack("<I", self.read(functions + 4 * ordinal, 4)[1])[0]
            found.append((self.read(name, 64)[1].split(b"\0")[0].decode(), self.describe(self.base + function)[-1]))
        return sorted(found)


def difference(kind, wanted, found):
    if isinstance(wanted, list) and isinstance(found, list) and len(wanted) == len(found):
        pairs = [(a, b) for a, b in zip(wanted, found) if a != b][:3]
        return f"different {kind}: " + "; ".join(f"wanted {a} got {b}" for a, b in pairs)
    return f"different {kind}: wanted {wanted} got {found}"


def compare(case, d, wanted, found):
    """The first difference between two images, or None."""
    wanted, found = Image(d / wanted, case["names"]), Image(d / found, case["names"])
    if case["mode"] == "lto":
        views = [("names", wanted.ir_rows(), found.ir_rows()), ("exports", wanted.exports, found.exports)]
    else:
        views = [("names", wanted.rows(), found.rows())]
        # GNU ld sorts a script's wildcards; /merge interleaves the .xd sections.
        ordered = "gnu" not in case["mode"] and not any("/merge:.xd" in option for option in case["options"])
        a, b = wanted.definitions(ordered), found.definitions(ordered)
        if case["mode"].startswith("relink"):
            # A relink moves grown code to its section's reserve.
            for kept in (a, b):
                kept[".text"] = sorted(kept.get(".text", []))
        views += [(f"definitions in {name}", a.get(name), b.get(name)) for name in sorted({*a, *b})]
        for row in found.rows():
            if any(str(part).startswith(("RVA", "section")) for part in row[3:]):
                return f"inconsistent relocations: {row}"
    return next((difference(*view) for view in views if view[1] != view[2]), None)


def compile_object(case, d, name, tools):
    source, output = f"{name}.s", f"{name}.o"
    target, flags = case["objects"][name]
    if case["mode"] == "lto":
        source = f"{name}.ll"
        command = [tools.clang, "-c", "-Wno-override-module", f"--target={target}", *flags, source, "-o", output]
    elif "gnu" in case["mode"]:
        command = [f"{target}-as", source, "-o", output]
    else:
        command = [tools.clang, f"--target={target}", "-c", source, "-o", output]
    result = run(command, d)
    if result.returncode != 0:
        raise Failed(result.stderr[-300:])


def make_archives(case, d, tools):
    for archive, members in case["archives"].items():
        (d / archive).unlink(missing_ok=True)
        run([tools.ar, "rcs", archive, *(f"{member}.o" for member in members)], d)


def link_command(case, linker, output, tools):
    """The link with "bald" or the "reference"."""
    if "gnu" in case["mode"]:
        program = [tools.gnu_bald / f"{case['arch']}-w64-mingw32-ld", "--no-fork"] if linker == "bald" \
            else [f"{case['arch']}-w64-mingw32-ld"]
        prefix = "_" if case["arch"] == "i686" else ""
        return [*program, "-e", f"{prefix}entry", "-o", output, "-u", f"{prefix}tab", *case["options"],
                *case["inputs"]]
    program = [tools.bald, "-flavor", "lld-link", "--no-fork"] if linker == "bald" else [tools.lld_link]
    return [*program, f"/out:{output}", *case["options"], *case["inputs"]]


def classify(case, d, tools):
    """"agree", both links' "rejected", an accepted difference ("reference ..."), or a finding."""
    make_archives(case, d, tools)
    commands = [link_command(case, linker, f"{linker}.exe", tools) for linker in ("reference", "bald")]
    reference, bald = (run(command, d) for command in commands)
    log = "".join(f"$ {' '.join(map(str, command))}\n{result.stdout}{result.stderr}\n"
                  for command, result in zip(commands, (reference, bald)))
    (d / "log").write_text(log)
    if bald.returncode not in (0, 1):
        return f"bald crash or hang (status {bald.returncode})"
    if reference.returncode is None or reference.returncode < 0:
        return "reference crash"
    if bald.returncode and "absolute ADDR32NB" in bald.stderr:
        # An absolute's RVA below the image base: lld-link wraps it silently.
        return "reference wraps an absolute's RVA"
    if reference.returncode and not bald.returncode:
        if "gnu" in case["mode"] and "undefined" in reference.stderr and not re.search(
                r"^(?!.*warning:).*multiple definition", reference.stderr, re.M):
            # GNU ld fetches nothing for a weak reference it has seen first.
            return "reference leaves a weak reference undefined"
        if case["mode"] == "lto" and re.search(r"undefined symbol: __declspec\(dllimport\)", reference.stderr):
            # Whether lld-link finds the definition behind `__imp_` depends on
            # which of a weak and an ordinary reference its symbol table keeps.
            return "reference misses the definition behind an import"
    if bool(reference.returncode) != bool(bald.returncode):
        failed, result = ("reference", reference) if reference.returncode else ("bald", bald)
        error = next((line for line in result.stderr.splitlines() if "error" in line or "undefined" in line), "")
        return f"only {failed} fails: {error[:200]}"
    if reference.returncode:
        return "rejected"
    return compare(case, d, "reference.exe", "bald.exe") or "agree"


def place(rng, count):
    """Command-line inputs and libraries' members for objects 0 to `count`."""
    direct, lazy, archives = [], [], {}
    share = rng.choice([0, 0.3, 0.6, 1])
    for index in range(1, count):
        (lazy if rng.random() < share else direct).append(f"o{index}")
    while lazy:
        taken = rng.choice([rng.randint(1, len(lazy)), len(lazy)])
        archives[f"l{len(archives)}.lib"], lazy = lazy[:taken], lazy[taken:]
    inputs = ["o0.o", *(f"{name}.o" for name in direct), *archives]
    if rng.random() < 0.4:
        rng.shuffle(inputs)
    return inputs, archives


def options(rng, mode, plan):
    p, some = plan.prefix, rng.choice
    if "gnu" in mode:
        chosen = ["--gc-sections", "--allow-multiple-definition", f"--defsym={p}s1={p}s0", f"--defsym={p}s2=0x44",
                  "--whole-archive", "-s", "--exclude-all-symbols", f"--undefined={p}s3", "--wrap=s1",
                  "--disable-dynamicbase"]
        kept = [option for option in chosen if rng.random() < 0.1]
        if any(option.endswith("s1=" + p + "s0") for option in kept):
            # GNU ld's GC keeps the definition the assignment replaced.
            kept = [option for option in kept if option != "--gc-sections"]
        return kept
    fixed = ["/entry:entry", "/nodefaultlib", "/subsystem:console"]
    if mode == "arm64ec":
        fixed.append("/machine:arm64ec")
    if mode == "lto":
        fixed += [f"/machine:{'x64' if plan.arch == 'x86_64' else 'x86'}", *["/safeseh:no"] * (plan.arch == "i686")]
        named = [name.text for name in plan.names if name.kind != "undefined-weak"] or ["entry"]
        chosen = ["/opt:noref", "/opt:noref", "/opt:noicf", "/dll", "/dll", "/debug", f"/include:{p}{some(named)}",
                  "/opt:lldlto=0", "/opt:lldltopartitions=3"]
        return fixed + [option for option in chosen if rng.random() < 0.15]
    chosen = ["/opt:ref", "/opt:noref", "/opt:icf", "/force:multiple", "/force:unresolved", "/force",
              f"/alternatename:{p}s1={p}s0", f"/alternatename:{p}s2={p}s3", f"/include:{p}s3", "/merge:.foo=.data",
              "/merge:.bar=.rdata", "/merge:.xd=.foo", "/debug", "/section:.foo,er"]
    return [*fixed, f"/include:{p}tab", *(option for option in chosen if rng.random() < 0.12)]


def generate(mode, seed, d, tools):
    """Write a case's sources and objects."""
    rng = random.Random(f"{mode}/{seed}")
    kind = mode.removeprefix("relink-")
    arches = {"msvc": ["x86_64", "i686", "aarch64"], "gnu": tools.gnu_arches, "arm64ec": ["x86_64"],
              "lto": ["x86_64", "x86_64", "i686"]}[kind]
    arch, count = rng.choice(arches), rng.randint(2, 6)
    if kind == "lto":
        plan = cases.ir_plan(rng, seed, arch, count)
        flags = [["-flto"], ["-flto"], ["-flto=thin"], ["-ffunction-sections"]]
        objects = {f"o{i}": (f"{arch}-pc-windows-msvc", [*rng.choice(flags), rng.choice(["-O0", "-O2"])])
                   for i in range(count)}
    else:
        plan = cases.plan(rng, seed, arch, count, kind == "gnu")
        if kind == "arm64ec":
            cases.add_ec_functions(plan, rng)
        machines = plan.machines or [arch] * count
        suffix = "w64-mingw32" if kind == "gnu" else "pc-windows-msvc"
        objects = {f"o{i}": (f"{machine}-{suffix}", []) for i, machine in enumerate(machines)}
    inputs, archives = place(rng, count)
    case = {"mode": mode, "arch": arch, "names": [name.text for name in [*plan.names, *plan.functions]],
            "objects": objects, "archives": archives, "options": options(rng, kind, plan), "inputs": inputs}
    for index, name in enumerate(objects):
        write = cases.ir_source if kind == "lto" else cases.object_source
        (d / f"{name}{'.ll' if kind == 'lto' else '.s'}").write_text(write(plan, index))
        compile_object(case, d, name, tools)
    (d / "case.json").write_text(json.dumps(case, indent=1))
    return case, plan, rng


def warnings(text):
    return sorted(line for line in text.splitlines()
                  if "warning" in line and "incremental" not in line and "fast relink" not in line)


def relink(case, plan, rng, d, tools, steps):
    """Edit objects between incremental relinks; compare each with a full link."""
    versions = [(0, 0)] * plan.count
    sources = [(d / f"o{i}.s").read_text() for i in range(plan.count)]
    flag = "--incremental" if plan.gnu else "/incremental"
    commands = {output: [*link_command(case, "bald", output, tools), flag, "--stats"]
                for output in ("bald.exe", "full.exe")}
    history = []
    for step in range(RELINKS):
        before = list(versions), list(sources)
        for index in rng.sample(range(plan.count), rng.choice([1, 1, 1, 2]) if step else 0):
            structure, edit = versions[index]
            versions[index] = (structure + 1, 0) if rng.random() < 0.25 else (structure, (edit + 1) % 8)
            source = cases.object_source(plan, index, *versions[index])
            if source == sources[index]:
                continue
            sources[index] = source
            (d / f"o{index}.s").write_text(source)
            compile_object(case, d, f"o{index}", tools)
        make_archives(case, d, tools)
        history.append(f"step {step}: versions {versions}")
        bald = run(commands["bald.exe"], d, d / "cache")
        full = run(commands["full.exe"], d, "0")
        (d / "log").write_text("\n".join(history) + "".join(
            f"\n$ {' '.join(map(str, commands[output]))}\n{result.stdout}{result.stderr}"
            for output, result in (("full.exe", full), ("bald.exe", bald))))
        patched = "patch-link" in bald.stderr
        steps["patched" if patched else "unchanged" if "null-link" in bald.stderr else "linked in full"] += 1
        if bald.returncode != full.returncode:
            return f"step {step}: relink exits {bald.returncode}, full link {full.returncode}"
        if full.returncode not in (0, 1):
            return f"bald crash or hang (status {full.returncode})"
        if full.returncode:
            # Take the edit back: a chain of failing links relinks nothing.
            if step == 0:
                return "rejected"
            versions, restored = before
            for index, source in enumerate(restored):
                if source != sources[index]:
                    (d / f"o{index}.s").write_text(source)
                    compile_object(case, d, f"o{index}", tools)
            sources = restored
            continue
        found = compare(case, d, "full.exe", "bald.exe")
        if not found and patched and warnings(full.stderr) != warnings(bald.stderr):
            found = difference("warnings", warnings(full.stderr), warnings(bald.stderr))
        if found:
            return f"step {step}: {found}"
    return "agree"


def is_finding(verdict):
    return not (verdict in ("agree", "rejected") or verdict.startswith(("reference", "generator")))


def run_seed(mode, seed, tools, work, steps):
    d = work / mode / f"seed-{seed}"
    shutil.rmtree(d, ignore_errors=True)
    d.mkdir(parents=True)
    try:
        case, plan, rng = generate(mode, seed, d, tools)
        verdict = relink(case, plan, rng, d, tools, steps) if mode.startswith("relink") else classify(case, d, tools)
    except Failed as error:
        verdict = "generator input rejected"
        if tools.verbose:
            print(f"{mode} seed {seed}: {error}")
    if is_finding(verdict):
        (d / "verdict").write_text(verdict + "\n")
    else:
        shutil.rmtree(d)
    return seed, verdict


def reduce(mode, seed, tools, work):
    """Delta-debug a kept finding: options, inputs, then source lines."""
    if mode.startswith("relink"):
        sys.exit("--reduce shrinks single links, not relink chains")
    kept = work / mode / f"seed-{seed}"
    if not (kept / "case.json").exists():
        sys.exit(f"no finding at {kept}")
    d = kept.with_name(f"seed-{seed}-reduced")
    shutil.rmtree(d, ignore_errors=True)
    shutil.copytree(kept, d)
    case = json.loads((d / "case.json").read_text())

    def kind(verdict):
        """The verdict without what a smaller case may change: the values that
        differ, and the names in an error."""
        return verdict.split(":")[0] if verdict.startswith("different") else re.sub(r"\b\w*[sf]\d+\b", "", verdict)

    wanted = kind((d / "verdict").read_text().strip())

    def holds(candidate):
        return kind(classify(candidate, d, tools)) == wanted

    if not holds(case):
        sys.exit(f"{mode} seed {seed} no longer fails with {wanted!r}")
    for key in ("options", "inputs"):
        for part in list(case[key]):
            candidate = {**case, key: [other for other in case[key] if other != part]}
            if part != "o0.o" and holds(candidate):
                case = candidate
    linked = {name.removesuffix(".o") for name in case["inputs"] if name.endswith(".o")}
    linked |= {member for name in case["inputs"] for member in case["archives"].get(name, [])}
    changed = True
    while changed:
        changed = False
        for name in sorted(linked):
            source = d / f"{name}{'.ll' if mode == 'lto' else '.s'}"
            lines = source.read_text().splitlines()
            size = max(len(lines) // 2, 1)
            while size:
                at = 0
                while at < len(lines):
                    source.write_text("".join(f"{line}\n" for line in lines[:at] + lines[at + size:]))
                    try:
                        compile_object(case, d, name, tools)
                        smaller = holds(case)
                    except Failed:
                        smaller = False
                    if smaller:
                        del lines[at:at + size]
                        changed = True
                    else:
                        at += size
                size //= 2
            source.write_text("".join(f"{line}\n" for line in lines))
            compile_object(case, d, name, tools)
    print(f"{mode} seed {seed}: {classify(case, d, tools)}\n  {' '.join([*case['options'], *case['inputs']])}")
    (d / "case.json").write_text(json.dumps(case, indent=1))
    for name in sorted(linked):
        source = d / f"{name}{'.ll' if mode == 'lto' else '.s'}"
        print(f"-- {source.name} {' '.join([case['objects'][name][0], *case['objects'][name][1]])}")
        print(source.read_text(), end="")
    print(f"-- in {d}")


def find_tools(options, work):
    ar = shutil.which("llvm-ar", path=str(Path(options.clang).resolve().parent)) or shutil.which("llvm-ar")
    if not ar or not shutil.which(options.clang):
        sys.exit("needs clang, and llvm-ar beside it or on PATH")
    tools = argparse.Namespace(bald=os.path.abspath(options.bald), clang=options.clang, ar=ar, verbose=options.verbose,
                               lld_link=reference_lld("lld-link"), gnu_bald=work / "gnu-bald")
    if not os.path.exists(tools.bald):
        sys.exit(f"build the release binary first ({tools.bald} missing)")
    tools.gnu_arches = [arch for arch in ("x86_64", "i686")
                        if all(shutil.which(f"{arch}-w64-mingw32-{tool}") for tool in ("as", "ld"))]
    # Bald's GNU PE driver goes by the name it is run under.
    tools.gnu_bald.mkdir(parents=True, exist_ok=True)
    for arch in tools.gnu_arches:
        link = tools.gnu_bald / f"{arch}-w64-mingw32-ld"
        link.unlink(missing_ok=True)
        link.symlink_to(tools.bald)
    return tools


def usable(mode, tools, work):
    """Whether this host can run `mode`; says why not."""
    if "gnu" in mode and not tools.gnu_arches:
        print(f"skipping {mode}: no MinGW GNU as and ld")
        return False
    if mode == "lto":
        probe = work / "lto-probe"
        probe.mkdir(parents=True, exist_ok=True)
        (probe / "a.c").write_text("int entry(void) { return 0; }\n")
        run([tools.clang, "--target=x86_64-pc-windows-msvc", "-flto", "-c", "a.c"], probe)
        for linker in ([tools.lld_link], [tools.bald, "-flavor", "lld-link", "--no-fork"]):
            result = run([*linker, "/entry:entry", "/nodefaultlib", "/subsystem:console", "a.o"], probe)
            if result.returncode:
                print(f"skipping lto: {Path(linker[0]).name} cannot link bitcode here: {result.stderr.strip()[-200:]}")
                return False
        shutil.rmtree(probe)
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--mode", choices=MODES, action="append", help="repeat for several (default: all)")
    parser.add_argument("--seeds", help="an inclusive range A-B for each mode (default 1-400; "
                        "1-40 for relinks, which take several links each)")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    parser.add_argument("--work", type=Path, help="where findings stay (default: a new temporary directory)")
    parser.add_argument("--bald", default=str(ROOT / "target" / "release" / "bald"))
    parser.add_argument("--clang", default=os.environ.get("CLANG") or shutil.which("clang") or "clang")
    parser.add_argument("--reduce", type=int, metavar="SEED", help="shrink WORK/MODE/seed-SEED and stop")
    parser.add_argument("--verbose", action="store_true", help="print why a tool rejected a generated input")
    options = parser.parse_args()
    if options.reduce is not None and not (options.work and options.mode and len(options.mode) == 1):
        sys.exit("--reduce needs one --mode and the --work directory that kept the finding")
    work = (options.work or Path(tempfile.mkdtemp(prefix="bald-pe-resolution-"))).resolve()
    tools = find_tools(options, work)
    if options.reduce is not None:
        return reduce(options.mode[0], options.reduce, tools, work)
    findings = 0
    for mode in options.mode or MODES:
        if not usable(mode, tools, work):
            continue
        seeds = options.seeds or ("1-40" if mode.startswith("relink") else "1-400")
        first, last = (int(n) for n in seeds.split("-"))
        start, counts, steps = time.monotonic(), Counter(), Counter()
        with ThreadPoolExecutor(options.jobs) as pool:
            for seed, verdict in pool.map(lambda s: run_seed(mode, s, tools, work, steps), range(first, last + 1)):
                counts["findings" if is_finding(verdict) else verdict] += 1
                if is_finding(verdict):
                    print(f"{mode} seed {seed}: {verdict[:400]}", flush=True)
        findings += counts["findings"]
        print(f"{mode} ({time.monotonic() - start:.0f}s): " + ", ".join(
            f"{count} {what}" for what, count in [*counts.most_common(), *steps.most_common()]), flush=True)
    if findings:
        print(f"{findings} findings in {work} (`log` in each; --mode MODE --reduce SEED --work {work})")
        return 1
    if not options.work:
        shutil.rmtree(work, ignore_errors=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
