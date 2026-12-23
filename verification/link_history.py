#!/usr/bin/env python3
"""Check incremental x86-64 ELF histories against fresh links and a source oracle."""

import argparse
from collections import Counter
from dataclasses import dataclass
import itertools
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from static_elf_verification import require, section, static_image
from elf_facts import Elf
from lean_replay import lean_command
from link_unwind import controls as unwind_controls
from link_placement import capture as capture_placement, controls as placement_controls
from verify_static_relink_image import mapped, symbols


def install(path, data):
    if not path.exists() or path.read_bytes() != data:
        path.write_bytes(data)


def assemble(work, name, source):
    temp = work / "temp.o"
    subprocess.run(["as", "--64", "-o", temp], check=True, text=True,
                   input=source + '\n.section .note.GNU-stack,"",@progbits\n')
    install(work / (name + ".o"), temp.read_bytes())


def entry(work, extra=False):
    calls = "".join(f"call probe{i}\npush %rax\npush %rbx\npush %rcx\n" for i in range(2))
    config = "push setting_ptr(%rip)" if extra else ""
    word = ".globl setting_ptr\nsetting_ptr: .quad setting" if extra else ""
    assemble(work, "entry", f"""
.text
.globl _start
_start:
{calls}
{config}
mov $1,%eax
mov $1,%edi
mov %rsp,%rsi
mov ${56 if extra else 48},%edx
syscall
mov $60,%eax
xor %edi,%edi
syscall
.globl other
.type other,@function
other: push $73
pop %rax
ret
.size other,.-other
.section .text.unused,"ax",@progbits
.globl unused
unused: ret
.data
{word}
""")


def caller(work, i, name, *, frame=False):
    # PLT32 in the call, absolute 64 in the pointer, signed PC32 in the offset.
    # Provider bodies use only %rax. Preserve the three separate observations.
    assemble(work, f"caller{i}", f"""
.text
.globl probe{i}
.type probe{i},@function
probe{i}:
{".cfi_startproc" if frame else ""}
call {name}
mov %rax,%rcx
call *ptr{i}(%rip)
mov %rax,%rbx
lea rel{i}(%rip),%rax
movslq (%rax),%rdx
add %rdx,%rax
call *%rax
ret
{".cfi_endproc" if frame else ""}
.size probe{i},.-probe{i}
.data
.globl ptr{i},rel{i}
ptr{i}: .quad {name}
rel{i}: .long {name} - .
""")


def provider(work, obj, kind, value, padding=0, *, frame=True):
    sym = "target" if kind else f"unused_{obj}"
    section = '.section .text.target,"axG",@progbits,target,comdat' if kind == "group" else ".text"
    assemble(work, obj, f"""
{section}
.{"weak" if kind == "weak" else "globl"} {sym}
.type {sym},@function
.local body_{obj}
body_{obj}:
{sym}:
{".cfi_startproc" if frame else ""}
.fill {padding},1,0x90
push ${value}
pop %rax
ret
{".cfi_endproc" if frame else ""}
.size {sym},.-{sym}
""")


@dataclass
class Image:
    body: int
    observations: bytes
    fields: list
    entries: list

    @property
    def thunk(self):
        return any(self.entries[1::2])


def inspect(path, value, *, weak=False, alternate=False, gc=False, setting=None):
    elf, _, _ = static_image(path, None)
    syms = symbols(elf)

    def address(key):
        return syms[key]["value"]

    require(elf.entry == address("_start"), "entry point")
    require(("unused" in syms) != gc, "stale section liveness")
    require(syms["target"]["bind"] == (2 if weak else 1), "stale binding")
    expected = []
    sites = []

    def file_offset(place):
        load, = [p for p in elf.segments if p["type"] == 1 and p["vaddr"] <= place < p["vaddr"] + p["filesz"]]
        return load["offset"] + place - load["vaddr"]

    def record(kind, place, target, addend=0):
        offset = file_offset(place)
        width = 8 if kind == "abs64" else 4
        expected = target + addend - (0 if kind == "abs64" else place)
        raw = elf.data[offset:offset + width]
        require(raw == expected.to_bytes(width, "little", signed=width == 4), f"{kind} mismatch at {place:#x}")
        sites.extend((kind, offset, place, target, addend))

    # A call may go to a jump that a moved body left. Require a single executable
    # near jump to that exact body. All pointers agree on the body or on that jump.
    canonical = None
    entries = []
    for i in range(2):
        other = alternate and i == 1
        body = address("other" if other else "target")
        site = address(f"probe{i}")
        ptr = address(f"ptr{i}")
        base = address(f"rel{i}")
        direct = mapped(elf, site, 5, 5)
        pointer = mapped(elf, ptr, 8, 6)
        delta = mapped(elf, base, 4, 6)
        target = int.from_bytes(pointer, "little")
        require(direct[0] == 0xe8, f"probe{i} call")
        callee = site + 5 + int.from_bytes(direct[1:], "little", signed=True)
        if callee != body:
            jump = mapped(elf, callee, 5, 5)
            require(jump[0] == 0xe9 and callee + 5 + int.from_bytes(jump[1:], "little", signed=True) == body,
                    f"probe{i} stale call or invalid entry thunk")
        entries.extend((body, file_offset(callee) if callee != body else 0))
        if not other:
            require(canonical in (None, target), "callers disagree on function pointer identity")
            canonical = target
        require(target in (body, callee), f"probe{i} stale pointer")
        require(base + int.from_bytes(delta, "little", signed=True) == target, f"probe{i} stale offset")
        expected.extend([73 if other else value] * 3)
        record("plt32", address("_start") + i * 8 + 1, site, -4)
        record("plt32", site + 1, callee, -4)
        record("pc32", site + 10, ptr, -4)
        record("pc32", site + 20, base, -4)
        record("abs64", ptr, target)
        record("pc32", base, target)
    if setting is not None:
        require(address("setting") == setting, "setting symbol")
        require(mapped(elf, address("setting_ptr"), 8, 6) == struct.pack("<Q", setting), "setting field")
        expected.append(setting)
        record("abs64", address("setting_ptr"), setting)
        record("pc32", address("_start") + 18, address("setting_ptr"), -4)
    want = struct.pack(f"<{len(expected)}Q", *reversed(expected))
    return Image(address("target"), want, sites, entries)


def audit(path, value, **options):
    image = inspect(path, value, **options)
    run = subprocess.run([path], capture_output=True, timeout=5)
    require(run.returncode == 0 and run.stdout == image.observations, f"{path}: expected {image.observations!r}, got {run}")
    return image


def controls(path, value, **options):
    # Never execute the damaged images. Corrupt each observed relocation
    # separately, including the references from the callers to their data.
    fields = inspect(path, value, **options).fields
    temp = path.with_name("damaged")
    for offset in fields[1::5]:
        damaged = bytearray(path.read_bytes())
        damaged[offset] ^= 1
        temp.write_bytes(damaged)
        try:
            inspect(temp, value, **options)
        except ValueError:
            continue
        raise ValueError(f"accepted corrupted relocation at {offset}")


def lean_controls(trace):
    command = lean_command("LinkReplay")
    # The first row is the unmodified direct seed. Make independent
    # corruptions in both the producer's input and its observed file.
    row = trace.links[0].split()
    source = Path(row[3]) / "left.o"
    out = Path(row[1])
    elf, _, _ = static_image(out, None)
    load = next(i for i, p in enumerate(elf.segments) if p["type"] == 1 and p["flags"] == 5)
    # Fields in each 5-token tuple are kind, file offset, place, target, addend.
    fields = trace.layout[0].split()[1:]
    call, pointer, delta = (int(fields[5 * field + 1]) for field in (1, 4, 5))
    stale = "observed bytes do not implement current source"

    def reject(args, reason, prior=""):
        result = subprocess.run(command, text=True, input=prior + " ".join(args) + "\n", capture_output=True)
        require(result.returncode > 0 and reason in result.stderr,
                f"expected {reason} for {args}, got {result}")

    # Two equal snapshots from an older image satisfy a local equality
    # test. They must fail after a different publication in this history.
    index = next(i for i, line in enumerate(trace.links) if line.startswith("rejected "))
    previous = trace.links[index - 1]
    refused = trace.links[index].split()
    stale_pair = refused.copy()
    stale_pair[1:3] = [row[1], row[1]]
    reject(stale_pair, "rejection does not follow the last publication", previous + "\n")
    damaged_after = refused.copy()
    damaged_after[2] = row[1]
    reject(damaged_after, "unjustified rejection or damaged output", previous + "\n")

    def changed(args, path, data, reason, prior=""):
        # Reuse the captured names and argv, including -T and the archive.
        original = path.read_bytes()
        try:
            path.write_bytes(data)
            reject(args, reason, prior)
        finally:
            path.write_bytes(original)

    controls = [
        (out, call, stale), (out, pointer, stale), (out, delta, stale),
        (out, call - 1, stale), (out, 24, "wrong entry point"),
        (out, elf.phoff + load * elf.phentsize + 4, "load permissions"),
        (source, section(Elf(source.read_bytes()), ".text")["offset"] + 1, stale),
    ]
    for path, offset, reason in controls:
        damaged = bytearray(path.read_bytes())
        damaged[offset] ^= 1
        changed(row, path, damaged, reason)

    # The history profile ignores non-allocated stack notes. Only the fresh
    # reference rejects this request, even on an otherwise justified refusal.
    for args, prior, reason in ((row, "", "fresh Lean comparison"),
                                (refused, previous + "\n", "unexpected Lean refusal")):
        obj = Path(args[3]) / "left.o"
        damaged = bytearray(obj.read_bytes())
        elf = Elf(damaged)
        note = section(elf, ".note.GNU-stack")
        damaged[elf.shoff + note["idx"] * elf.shentsize + 8] |= 4
        changed(args, obj, damaged, reason + ": unsupported stack request", prior)

    def example(arg):
        return next(line.split() for line in trace.links if arg in line.split()[4:])

    reject([*row, "--unknown"], "unsupported static link arguments")
    gc = example("--gc-sections")
    reject(gc[:-1], "ambiguous or missing unused")
    assignment = example("--defsym=setting=101")
    reject([*assignment[:-1], "--defsym=setting=103"], "stale absolute assignment")
    script = example("-T")
    path = Path(script[3]) / "value.ld"
    changed(script, path, b"setting = 113;\n", "stale absolute assignment")
    changed(script, path, path.read_bytes() + b"setting = 113;\n", "invalid setting script")

    archive = example("lib.a")
    path = Path(archive[3]) / "lib.a"
    # GNU armap follows the magic and first 60-byte header. Check an
    # incorrect member offset and an incorrect symbol independently.
    count, = struct.unpack_from(">I", path.read_bytes(), 68)
    for offset in (72, 72 + 4 * count):
        damaged = bytearray(path.read_bytes())
        damaged[offset] ^= 1
        changed(archive, path, damaged, "archive index mismatch")
    # The layout trace identifies bytes to damage. LinkReplay receives
    # only the invocation and files, with no jump or field coordinates.
    for line in trace.layout[::2]:
        fields, metadata = line.split(" | ")
        jumps = [int(x) for x in metadata.split()[1::2] if int(x)]
        if not jumps:
            continue
        path, *sites = fields.split()
        forwarded = next(link.split() for link in trace.links if link.split()[1] == path)
        image = Path(path)
        # Damage E9, its displacement, a call, a non-redirected field,
        # and a PC-relative word, one at a time.
        for offset in (jumps[0], jumps[0] + 1, int(sites[6]), int(sites[11]), int(sites[26])):
            damaged = bytearray(image.read_bytes())
            damaged[offset] ^= 1
            changed(forwarded, image, damaged, "invalid forwarding image")
        break
    else:
        raise ValueError("no forwarded source revision exercised")
    changed(row, Path(row[3]) / "dependencies", b"entry.o", "missing cache dependency")
    unwind_controls(trace, changed)
    placement_controls(trace, changed)
    print("Lean rejected source, executable, forwarding, argv, script, archive and rejection mutations.", flush=True)


def lean_history(trace, directory):
    directory.mkdir()
    subprocess.run([*lean_command("LinkReplay"), "--emit-dir", directory], check=True,
                   text=True, input="\n".join(trace.links) + "\n")
    count = len(trace.layout) // 2
    require(len(list(directory.iterdir())) == count, "wrong number of fresh Lean executables")
    for i in range(count):
        image = directory / str(i)
        image.chmod(0o700)
        expected = (trace.root / str(i) / "expected").read_bytes()
        run = subprocess.run([image], capture_output=True, timeout=5)
        require(run.returncode == 0 and run.stdout == expected,
                f"Lean revision {i}: expected {expected!r}, got {run}")
    print(f"Executed {count} incremental Lean links identical to fresh links and matching both Bald runs.",
          flush=True)
    # Use the same last good request on either side of two consecutive
    # failures. A complete baseline needs no work. A short or damaged one
    # must be repaired exactly once, then survive both failures.
    first = next(i for i, line in enumerate(trace.links) if line.startswith("rejected "))
    last = trace.links[first - 1]
    require(trace.links[first + 1].startswith("rejected "), "missing consecutive refusals")
    history = "\n".join([last, *trace.links[first:first + 2], last]) + "\n"
    image = (directory / str(first - 1)).read_bytes()
    for seed, nulls in [(image, 2), (image[:32], 1), (bytes(x ^ 0xff for x in image) + b"old", 1)]:
        path = directory.parent / "baseline"
        path.write_bytes(seed)
        run = subprocess.run([*lean_command("LinkReplay"), "--baseline", path], check=True,
                             text=True, input=history, stdout=subprocess.PIPE)
        require(f", {nulls} edits needed none." in run.stdout, f"wrong null edit count: {run.stdout}")
    print("Lean repaired stale baselines and retained the file across consecutive errors.", flush=True)


def thunk_controls(trace, replay):
    for i in range(0, len(trace.layout), 2):
        row, metadata = trace.layout[i].split(" | ")
        jumps = [int(x) for x in metadata.split()[1::2] if int(x)]
        if not jumps:
            continue
        # Check the branch opcode and displacement independently.
        path, fields = row.split(" ", 1)
        for offset in (jumps[0], jumps[0] + 1):
            damaged = bytearray(Path(path).read_bytes())
            damaged[offset] ^= 1
            mutant = trace.root / "damaged"
            mutant.write_bytes(damaged)
            text = f"{mutant} {fields} | {metadata}\n{trace.layout[i + 1]}\n"
            result = subprocess.run(["lean", "-DwarningAsError=true", "--run", replay],
                                    text=True, input=text, capture_output=True)
            require(result.returncode > 0 and "inconsistent entry or thunk in" in result.stderr,
                    f"expected invalid thunk at {offset}, got {result}")
        print("Lean rejected both near jump mutations.", flush=True)
        return
    raise ValueError("no incremental entry thunks exercised")


class Trace:
    def __init__(self, root):
        self.root = root
        self.layout = []
        self.links = []
        require(not any(c.isspace() for c in str(root)), "manifest paths cannot contain whitespace")
        root.mkdir()

    def append(self, work, route, argv, result, ref):
        from link_dependencies import check_dependencies

        snap = self.root / str(len(self.layout) // 2)
        snap.mkdir()
        (snap / "expected").write_bytes(ref.observations)
        (snap / "dependencies").write_text(" ".join(check_dependencies(work, argv)))
        capture_placement(work, snap)
        for name, image in (("out", result), ("fresh", ref)):
            path = snap / name
            path.write_bytes((work / name).read_bytes())
            self.layout.append(" ".join(map(str, [path, *image.fields, "|", *image.entries])))
        self.inputs(work, snap, [route, snap / "out", snap / "fresh"], argv)

    def rejection(self, work, before, after, argv):
        snap = self.root / f"reject-{len(self.links)}"
        snap.mkdir()
        (snap / "before").write_bytes(before)
        (snap / "after").write_bytes(after)
        self.inputs(work, snap, ["rejected", snap / "before", snap / "after"], argv)

    def inputs(self, work, snap, paths, argv):
        for name in argv:
            if name.endswith((".o", ".a", ".ld")):
                (snap / name).write_bytes((work / name).read_bytes())
        self.links.append(" ".join(map(str, [*paths, snap, *argv])))


class History:
    def __init__(self, work, linker, trace, *, prefix=None):
        self.trace = trace
        work.mkdir()
        self.work = work
        (work / "ld.lld").symlink_to(linker)
        self.out = work / "out"
        self.incremental_layout = True
        self.stats = Counter()
        self.last = None
        if prefix is None:
            prefix = ("entry.o", "caller0.o", "caller1.o")
            entry(work)
            for i in range(2):
                caller(work, i, "target")
        self.prefix = prefix

    def program(self, warm):
        return self.work / "ld.lld"

    def invoke(self, args, warm):
        env = dict(os.environ, BALD_CACHE=str(self.work / "cache") if warm else "0",
                   BALD_INTERNAL_REPLACE_SPACING="0", DEBUGINFOD_URLS="")
        output = str(self.out.relative_to(self.work)) if warm else "fresh"
        command = [self.program(warm), "--no-fork", "--threads=1", "--stats", "-static", "--eh-frame-hdr",
                   "--incremental" if warm else "--no-incremental", "--build-id=none",
                   "-e", "_start", "-o", output, *self.prefix, *args]
        if warm and not self.incremental_layout:
            command.remove("--incremental")
        return subprocess.run(command, env=env, cwd=self.work, capture_output=True, text=True, timeout=30)

    def step(self, label, value, args=("left.o", "right.o"), *, routes=(), move=False, **options):
        fresh = self.work / "fresh"
        fresh.unlink(missing_ok=True)
        run = self.invoke(args, False)
        require(run.returncode == 0, f"{label} fresh: {run.stderr}")
        ref = audit(fresh, value, **options)
        run = self.invoke(args, True)
        require(run.returncode == 0, f"{label} incremental: {run.stderr}")
        fast = re.search(r"bald: (null|patch|replace)-link:", run.stderr)
        route = fast[1] if fast else "full"
        require(route != "full" or re.search(r"bald:\s+write:", run.stderr), run.stderr)
        require(not routes or route in routes, f"{label}: expected {routes}, got {route}\n{run.stderr}")
        try:
            result = audit(self.out, value, **options)
        except (ValueError, KeyError) as err:
            raise ValueError(f"{label} {route}: {err}\n{run.stderr}") from err
        require(not move or self.last != result.body, f"{label}: entry did not move")
        if self.trace:
            self.trace.append(self.work, route, run.args[1:], result, ref)
        if result.thunk:
            self.stats["via thunk"] += 1
        self.stats[route] += 1
        self.last = result.body

    def reject(self, label, reason):
        before = self.out.read_bytes()
        args = ("left.o", "right.o")
        for warm in (False, True):
            run = self.invoke(args, warm)
            require(run.returncode > 0 and reason in run.stderr, f"{label}: {run}")
        after = self.out.read_bytes()
        require(after == before, f"{label}: LLD policy lost the last good image")
        if self.trace:
            self.trace.rejection(self.work, before, after, run.args[1:])
        self.stats["rejected"] += 1


PATCH = ("patch", "replace")
FULL = ("full",)
NULL = ("null",)


def movement(h):
    w = h.work
    provider(w, "left", "weak", 3)
    provider(w, "right", None, 4, 16)
    h.step("seed", 3, weak=True, routes=FULL)
    h.step("unchanged", 3, weak=True, routes=NULL)
    provider(w, "left", "weak", 5, 256)
    h.step("growth", 5, weak=True, move=True, routes=PATCH)
    provider(w, "right", "strong", 7, 128)
    h.step("promotion", 7, move=True, routes=PATCH)
    controls(h.out, 7)
    provider(w, "right", "strong", 9, 128)
    h.step("winning body", 9, routes=PATCH)
    provider(w, "left", "weak", 13, 256)
    h.step("losing body", 9, routes=PATCH)
    provider(w, "left", "strong", 13, 256)
    h.reject("duplicate", "duplicate symbol: target")
    provider(w, "left", None, 13, 256)
    provider(w, "right", None, 4, 16)
    h.reject("removed", "undefined symbol: target")
    provider(w, "left", "weak", 3)
    h.step("restore after errors", 3, weak=True)
    provider(w, "left", "weak", 5)
    h.step("post-recovery edit", 5, weak=True, routes=PATCH)


def walk(k, n):
    # Eulerian tour of the de Bruijn graph. Each edge appends the
    # last letter of one n-revision history, including null transitions.
    remaining = {key: list(reversed(range(k))) for key in itertools.product(range(k), repeat=n-1)}
    trail = [(0,) * (n-1)]
    out = []
    while trail:
        keys = remaining[trail[-1]]
        if keys:
            trail.append(trail[-1][1:] + (keys.pop(),))
        else:
            out.append(trail.pop()[-1])
    tour = [0] * (n-2) + out[::-1]
    windows = {tuple(tour[i:i+n]) for i in range(len(tour)-n+1)}
    require(len(windows) == len(tour)-n+1 == k**n, "incomplete history coverage")
    return tour


def winners(h, length):
    states = [
        ("weak", 11, 0, None, 29, False),
        ("weak", 11, 192, None, 29, True),
        ("weak", 13, 192, "strong", 29, False),
        ("weak", 17, 192, "strong", 31, True),
        ("strong", 19, 0, "weak", 37, False),
        ("weak", 23, 64, "weak", 41, True),
        (None, 23, 0, "weak", 43, False),
        (None, 23, 0, "strong", 47, True),
    ]
    tour = walk(len(states), length)
    old = None
    for new in tour:
        left, a, padding, right, b, other = states[new]
        provider(h.work, "left", left, a, padding)
        provider(h.work, "right", right, b, 48)
        caller(h.work, 1, "other" if other else "target")
        value = b if right == "strong" or not left else a
        weak = "strong" not in (left, right)
        h.step(f"winner {old}->{new}", value, weak=weak, alternate=other,
               routes=NULL if old == new else (*PATCH, "full"))
        old = new


def selection(h, *, emit=provider):
    w = h.work
    # COMDAT selection follows input order. The unused entry section must
    # disappear and reappear when section collection is changed.
    for a, b, reverse, gc in [(11, 17, False, False), (11, 19, False, False), (23, 19, True, False),
                              (23, 19, True, True), (29, 19, False, True), (29, 31, False, False)]:
        emit(w, "left", "group", a)
        emit(w, "right", "group", b)
        args = ["left.o", "right.o"]
        if reverse:
            args.reverse()
        if gc:
            args.append("--gc-sections")
        h.step("COMDAT", b if reverse else a, args, gc=gc)

    # The first eligible archive member wins. Change the order with
    # unchanged command line, then displace the archive by a direct object.
    for a, b, reverse, direct in [(31, 37, False, False), (41, 37, False, False),
                                  (41, 37, True, False), (41, 43, True, True), (41, 43, True, False)]:
        emit(w, "left", "strong", a)
        emit(w, "right", "strong", b)
        members = ("right.o", "left.o") if reverse else ("left.o", "right.o")
        (w / "lib.a").unlink(missing_ok=True)
        subprocess.run(["ar", "rcsD", "lib.a", *members], cwd=w, check=True)
        args = ["lib.a"]
        if direct:
            emit(w, "direct", "strong", 53)
            args.insert(0, "direct.o")
        h.step("archive", 53 if direct else (b if reverse else a), args)


def config(h, *, emit=provider):
    w = h.work
    entry(w, extra=True)
    emit(w, "left", "strong", 23)
    for script, setting in ((False, 101), (False, 103), (True, 107), (True, 109), (True, 107), (False, 101)):
        args = ["left.o"]
        if script:
            install(w / "value.ld", f"setting = {setting};\n".encode())
            args.extend(("-T", "value.ld"))
        else:
            args.append(f"--defsym=setting={setting}")
        h.step("changed symbol assignment", 23, args, setting=setting, routes=FULL)


def stale(h):
    w = h.work
    provider(w, "left", "weak", 3)
    provider(w, "right", None, 5)
    h.step("old seed", 3, weak=True)
    provider(w, "left", "weak", 7, 192)
    h.step("old placed", 7, weak=True, move=True, routes=PATCH)
    old = {p.name: p.read_bytes() for p in (h.out, *w.glob("cache*"))}
    require("cache.elf-replace" in old and "cache" in old, "no previous placement state")
    provider(w, "right", "strong", 11, 96)
    h.step("new placed", 11, move=True, routes=PATCH)
    for index, artifacts in enumerate([("out",), ("cache",), ("cache.elf-replace",), tuple(old),
                                       ("-out",), ("-cache",), ("short",)]):
        # Same inputs throughout the restoration. Reuse may only return the
        # current winner. An immediate new edit checks the repaired generation.
        for name in artifacts:
            if name.startswith("-"):
                (w / name[1:]).unlink()
            elif name == "short":
                (w / "cache").write_bytes(old["cache"][:32])
            else:
                (w / name).write_bytes(old[name])
        h.step(f"stale {artifacts}", 11 + index)
        provider(w, "right", "strong", 12 + index, 96)
        h.step(f"stale recovery {artifacts}", 12 + index, routes=PATCH)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--linker", type=Path, required=True)
    cli.add_argument("--work-dir", type=Path)
    cli.add_argument("--manifest", type=Path, help="new file for Lean and adjacent snapshot directory")
    cli.add_argument("--lean", action="store_true",
                     help="compare and run fresh Lean links, replay relocations and check mutations")
    cli.add_argument("--triples", action="store_true", help="exercise all ordered triples instead of pairs")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(dir=args.work_dir) as root:
        trace = None
        if args.manifest or args.lean:
            trace = Trace(args.manifest.resolve().with_suffix(".images") if args.manifest else Path(root) / "images")
        for test in (movement, selection, config, stale, winners):
            h = History(Path(root).resolve() / test.__name__, args.linker.resolve(strict=True), trace)
            if test is winners:
                test(h, 3 if args.triples else 2)
            else:
                test(h)
            print(test.__name__, dict(h.stats), flush=True)
        if args.manifest:
            with args.manifest.open("x") as file:
                print(*trace.links, sep="\n", file=file)
            (trace.root / "layout").write_text("\n".join(trace.layout) + "\n")
        if args.lean:
            lean_history(trace, Path(root).resolve() / "lean")
            lean_controls(trace)
            replay = Path(__file__).with_name("LinkLayoutReplay.lean")
            thunk_controls(trace, replay)
            subprocess.run(["lean", "-DwarningAsError=true", "--run", replay], check=True, text=True,
                           input="\n".join(trace.layout) + "\n")


if __name__ == "__main__":
    main()
