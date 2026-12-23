"""Random links in which it matters when an archive member is loaded.

A few files define and use the same few names, and most of them are members
of archives. LLD loads a member when a name asks for it, so the order of the
command line, of the archives and of the symbols decides which members take
part and whose definition of a name stands. Each definition holds a number that
says whose it is. The same numbers must be in the output of every linker, in
any order, since a linker is free to place contents as it likes. Each file
also has a constructor, and those must run in the same order."""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile

TARGET = {"pe": "x86_64-pc-windows-msvc", "macho": "arm64-apple-macos13", "wasm": "wasm32-unknown-unknown"}
LINKER = {"pe": "lld-link", "macho": "ld64.lld", "wasm": "wasm-ld"}
LEAN = {"pe": "PeLinkMain", "macho": "MachoLinkMain", "wasm": "WasmLinkMain"}
TAG = 0x5AFEC0DE
FIRST = 0x5AFEC0DF  # The same for constructors.


def tool(name):
    path = shutil.which(name) or shutil.which(f"{name}-18")
    if not path:
        sys.exit(f"{name} is needed")
    return path


CLANG, AR = tool("clang"), tool("llvm-ar")


class Case:
    def __init__(self, form, seed):
        r = self.r = random.Random(f"{form} {seed}")
        self.form, self.names = form, "abcdefg"[:r.randint(2, 7)]
        self.files, self.libraries, self.line, self.directives = {}, {}, [], {}
        for i in range(r.randint(2, 6)):
            if r.random() < .45:
                self.files[f"o{i}"] = self.body(.5)
                self.line.append(f"o{i}")
            elif form == "macho" and r.random() < .3:
                self.libraries[f"d{i}"] = None
                self.line.append(f"d{i}")
            else:
                self.line.append(self.library(f"l{i}"))
        if not self.files:
            self.files["o9"] = self.body(.5)
            self.line.append("o9")
        self.asked = [self.library(f"x{i}") for i in range(r.choice([0, 0, 1, 2]))] if form == "pe" else []
        if self.asked or form == "pe":
            for f in self.files:
                some = [f"/defaultlib:{x}" for x in self.asked if r.random() < .3]
                some += [f"/include:{n}" for n in self.names if r.random() < .05]
                self.directives[f] = r.sample(some, len(some))
        self.roots = r.sample(self.names, r.choice([0, 0, 1, 2]))
        self.whole = {x for x in self.libraries if x[0] == "l" and r.random() < .08}

    def library(self, name):
        members = [f"{name}m{j}" for j in range(self.r.randint(1, 4))]
        for m in members:
            self.files[m] = self.body(.3)
        self.libraries[name] = members
        return name

    def body(self, uses):
        kinds = self.r.choices(["use", "weak use", "define", "strong", None], [uses, .06, .3, .01, .63-uses], k=len(self.names))
        return [(k, n) for k, n in zip(kinds, self.r.sample(self.names, len(self.names))) if k]

    def number(self, file, name):
        return list(self.files).index(file)*16 + (self.names.index(name) if name else 15)

    def source(self, file):
        number = lambda name: f".long {self.number(file, name)}, {TAG:#x}"
        out = []
        if self.form == "pe":
            out += ['.section .data$m,"dw"', number(None)]
            # The runtime calls what is in this table, in order.
            out += ['.section .CRT$XCU,"dr"', f".long {self.number(file, None)}, {FIRST:#x}"]
            for kind, n in self.files[file]:
                if kind in ("define", "strong"):
                    group = f"discard,{n}" if kind == "define" else f"one_only,{n}"
                    out += [f'.section .data$m,"dw",{group}', f".globl {n}", f"{n}: {number(n)}"]
                else:
                    out += ['.section .data$r,"dw"', *([f".weak {n}", f"{n} = zero"] if kind == "weak use" else []), f".quad {n}"]
            if self.directives.get(file):
                out += ['.section .drectve,"yn"', f'.ascii " {" ".join(self.directives[file])} "']
        elif self.form == "macho":
            out += [".data", ".p2align 3", f".globl _mark_{file}", f"_mark_{file}: {number(None)}",
                    ".text", ".p2align 2", f"_first_{file}:", "ret", f".long {self.number(file, None)}, {FIRST:#x}",
                    ".section __DATA,__mod_init_func,mod_init_funcs", ".p2align 3", f".quad _first_{file}", ".data", ".p2align 3"]
            for kind, n in self.files[file]:
                if kind in ("define", "strong"):
                    out += [f".globl _{n}", *([f".weak_definition _{n}"] if kind == "define" else []), f"_{n}: {number(n)}"]
                else:
                    out += [f".globl _use_{file}_{n}", f"_use_{file}_{n}:",
                            *([f".weak_reference _{n}"] if kind == "weak use" else []), f".quad _{n}"]
            out.append(".subsections_via_symbols")
        else:
            def function(name, *code):
                return [f'.section .text.{name},"",@', f".globl {name}", f".type {name},@function", f"{name}:",
                        f".functype {name} () -> (i32)", *code, "end_function"]
            value = lambda name: f"i32.const {self.number(file, name)}"
            out += [f".functype {n} () -> (i32)" for n in self.names]
            out += function(f"mark_{file}", value(None))
            out += [f'.section .text.first_{file},"",@', f".type first_{file},@function", f"first_{file}:",
                    f".functype first_{file} () -> ()", value(None), "drop", "end_function",
                    '.section .init_array,"",@', ".p2align 2", f".int32 first_{file}"]
            for kind, n in self.files[file]:
                if kind in ("define", "strong"):
                    out += [*([f".weak {n}"] if kind == "define" else []), *function(n, value(n))]
                else:
                    out += [*([f".weak {n}"] if kind == "weak use" else []), *function(f"use_{file}_{n}", f"call {n}"),
                            f".export_name use_{file}_{n}, use_{file}_{n}"]
        return "\n".join(out) + "\n"

    def build(self, where):
        for f in self.files:
            (where/f"{f}.s").write_text(self.source(f))
        run([CLANG, f"--target={TARGET[self.form]}", "-c", *(f"{f}.s" for f in self.files)], where)
        for name, members in self.libraries.items():
            if members is None:
                strong = [n for n in self.names if self.r.random() < .3]
                weak = [n for n in self.names if n not in strong and self.r.random() < .2]
                lists = "".join(f"\n    {kind}: [ {', '.join('_' + n for n in some)} ]"
                                for kind, some in (("symbols", strong), ("weak-symbols", weak)) if some)
                (where/f"{name}.tbd").write_text(
                    f"--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: '/lib{name}.dylib'\n"
                    + (f"exports:\n  - targets: [ arm64-macos ]{lists}\n" if lists else "") + "...\n")
                continue
            # llvm-lib sorts the index and turns the members round.
            command = [tool("llvm-lib"), f"/out:{name}.lib"] if self.form == "pe" and self.r.random() < .5 else [AR, "rcs", f"{name}.lib"]
            run([*command, *(f"{m}.o" for m in members)], where)
            if self.form != "pe":
                (where/f"{name}.lib").rename(where/f"{name}.a")
        if self.form == "pe":
            (where/"start.s").write_text(".globl start\nstart: ret\n.data\n.globl zero\nzero: .quad 0\n")
            run([CLANG, f"--target={TARGET['pe']}", "-c", "start.s"], where)

    def arguments(self):
        if self.form == "pe":
            return ["/entry:start", "/subsystem:console", "/nodefaultlib:none", "/opt:noref,noicf", "/out:out", "start.o",
                    *(f"/alternatename:{n}=zero" for n in self.names), *(f"/include:{n}" for n in self.roots),
                    *(f"/wholearchive:{x}.lib" if x in self.whole else f"{x}.lib" if x in self.libraries else f"{x}.o" for x in self.line)]
        if self.form == "macho":
            path = lambda x: [f"{x}.tbd"] if x[0] == "d" else [f"{x}.o"] if x[0] == "o" else [*(["-force_load"] if x in self.whole else []), f"{x}.a"]
            return ["-arch", "arm64", "-platform_version", "macos", "13", "13", "-dylib", "-undefined", "dynamic_lookup", "-o", "out",
                    *(a for n in self.roots for a in ("-u", f"_{n}")), *(a for x in self.line for a in path(x))]
        path = lambda x: [f"{x}.o"] if x[0] == "o" else ["--whole-archive", f"{x}.a", "--no-whole-archive"] if x in self.whole else [f"{x}.a"]
        return ["--no-entry", "--export=__wasm_call_ctors", "--no-gc-sections", "--allow-undefined", "-o", "out",
                *(a for n in self.roots for a in ("-u", n)), *(a for x in self.line for a in path(x))]

    def link(self, where, linker):
        """The definitions in the output and the constructors in order, or None if the link fails."""
        out = where/"out"
        out.unlink(missing_ok=True)
        p = subprocess.run([linker, *self.arguments()], cwd=where, capture_output=True, text=True, timeout=60)
        if p.returncode:
            if not re.search("duplicate|COMDAT", p.stderr, re.IGNORECASE):
                raise AssertionError(f"{linker}: {p.stderr[:600]}")
            return None
        data = out.read_bytes()
        if self.form == "wasm":
            return wasm(data)
        word = lambda p: int.from_bytes(data[p:p+4], "little")
        found = lambda tag: [self.show(word(m.start()-4)) for m in re.finditer(tag.to_bytes(4, "little"), data)]
        first = found(FIRST) if self.form == "pe" else [self.show(word(p+4)) for p in initializers(data)]
        return sorted(found(TAG)), first

    def placed_as_ld64(self):
        """Whether Bald places the files by the command line, as ld64 does and ld64.lld does not."""
        kinds = ["o" if x in self.whole else x[0] for x in self.line]
        return self.form == "macho" and "l" in kinds and "o" in kinds[kinds.index("l"):]

    def show(self, number):
        file, name = list(self.files)[number//16], number % 16
        return file if name == 15 else f"{file}:{self.names[name]}"


def number_in(data, p):
    """An unsigned LEB128 number and where it ends."""
    value = shift = 0
    while True:
        value |= (data[p] & 127) << shift
        shift += 7
        p += 1
        if data[p-1] < 128:
            return value, p


def initializers(data):
    """Where the constructors of a Mach-O dylib are, in the order in which dyld calls them."""
    out, p = [], 32
    for _ in range(struct.unpack_from("<I", data, 16)[0]):
        command, size = struct.unpack_from("<II", data, p)
        if command == 0x19:  # LC_SEGMENT_64
            for s in range(p+72, p+72+80*struct.unpack_from("<I", data, p+64)[0], 80):
                length, offset = struct.unpack_from("<QI", data, s+40)
                kind = data[s+64]
                # Offsets of 4 bytes, or pointers whose upper bits can say where the next one is.
                # The image and its code start at address and offset 0.
                if kind == 0x16:
                    out += struct.unpack_from(f"<{length//4}I", data, offset)
                elif kind == 0x9:
                    out += [x & 0xfffffffff for x in struct.unpack_from(f"<{length//8}Q", data, offset)]
        p += size
    return out


def wasm(data):
    """What the functions return, or what the function that each calls returns. Then what
    the constructors drop, in order."""
    number = lambda p: number_in(data, p)
    p, bodies, imports = 8, [], 0
    while p < len(data):
        kind = data[p]
        size, p = number(p+1)
        if kind in (2, 10):
            count, q = number(p)
        if kind == 2:
            for _ in range(count):
                for _ in range(2):
                    length, q = number(q)
                    q += length
                if data[q] == 0:  # A function and its type.
                    imports += 1
                    q = number(q+1)[1]
                elif data[q] == 2:  # A memory: flags and limits.
                    flags = data[q+1]
                    q = number(q+2)[1]
                    q = number(q)[1] if flags & 1 else q
                else:
                    raise AssertionError(f"unexpected import of kind {data[q]}")
        if kind == 10:
            for _ in range(count):
                length, q = number(q)
                code = data[q+1:q+length]  # After the count of locals.
                value, after = number_in(code, 1) if code[0] in (0x10, 0x41) else (None, 1)
                bodies.append((code[0], value, code, code[after:after+1]))
                q += length
        p += size
    constructors = {imports+i: b[1] for i, b in enumerate(bodies) if b[0] == 0x41 and b[3] == b"\x1a"}

    def calls(code):
        out, q = [], 0
        while code[q] != 0x0b:
            if code[q] == 0x10:
                target, q = number_in(code, q+1)
                out.append(target)
            else:
                assert code[q] == 0x01, code  # Bald pads with nop.
                q += 1
        return out

    def meaning(body, inner=False):
        if body[0] != 0x10:
            return {0x41: body[1], 0x00: "trap"}.get(body[0])
        return None if inner else "import" if body[1] < imports else meaning(bodies[body[1]-imports], True)

    kept, first = [], []
    for i, b in enumerate(bodies):
        if b[0] == 0x10 and b[1] in constructors:
            first += [constructors[c] for c in calls(b[2])]
        # Linkers may share the function that traps among undefined weak names, and
        # the function that calls the constructors can be empty.
        elif imports+i not in constructors and b[0] not in (0x0b, 0x00):
            kept.append(f"{'calls ' if b[0] == 0x10 else ''}{meaning(b)}")
    return sorted(kept), first


def run(command, where):
    p = subprocess.run(command, cwd=where, capture_output=True, text=True, timeout=60)
    if p.returncode:
        raise AssertionError((command, p.stdout, p.stderr))


def check(form, seed, linkers):
    case = Case(form, seed)
    with tempfile.TemporaryDirectory() as where:
        where = Path(where)
        case.build(where)
        seen = {}
        for name, linker in linkers.items():
            try:
                seen[name] = case.link(where, linker)
            except AssertionError as e:
                seen[name] = str(e)
    def same(name):
        a, b = seen["lld"], seen[name]
        if form == "macho" and name == "bald" and isinstance(a, tuple) and isinstance(b, tuple):
            # The constructors can run in another order then, which C++ allows.
            return a[0] == b[0] and (a[1] == b[1] or case.placed_as_ld64())
        return a == b
    wrong = [name for name in seen if not same(name)]
    if isinstance(seen["lld"], str):
        wrong.append("lld")
    return seen["lld"] is not None, wrong, f"seed {seed}: {seen}\n  {case.arguments()}\n  {case.libraries}\n  {case.files}\n  {case.directives}"


def main(form):
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 150
    only = sys.argv[2:]
    linkers = {"lld": Path(os.environ["LLD_DIR"], LINKER[form]), "bald": Path(os.environ["BALD_DIR"], LINKER[form])}
    with tempfile.TemporaryDirectory() as links:
        linkers["lean"] = Path(links, LINKER[form])
        linkers["lean"].symlink_to(Path(os.environ["LEAN_PATH"], LEAN[form]).resolve(strict=True))
        with ThreadPoolExecutor(4) as pool:
            results = list(pool.map(lambda s: check(form, s, linkers), only or range(count)))
    bad = [(wrong, text) for _, wrong, text in results if wrong]
    for wrong, text in bad[:3]:
        print(f"{', '.join(wrong)}: {text}")
    if bad:
        tally = {name: sum(name in wrong for wrong, _ in bad) for name in linkers}
        sys.exit(f"{len(bad)} of {len(results)} links differ from LLD: {tally}")
    print(f"{len(results)} links keep the same definitions and order of constructors, {sum(not ok for ok, _, _ in results)} of them refused")
