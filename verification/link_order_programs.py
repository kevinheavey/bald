"""Random links in which it matters when an archive member is loaded.

A few files define and use the same few names, and most of them are members
of archives. LLD loads a member when a name asks for it, so the order of the
command line, of the archives and of the symbols decides which members take
part, whose definition of a name stands, and where contents go. Each
definition holds a number that says whose it is. The numbers in the output,
in order, must be the same with every linker. Bald is left out for Mach-O, where it
can put a member that another member asked for after that one."""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile

TARGET = {"pe": "x86_64-pc-windows-msvc", "macho": "arm64-apple-macos13", "wasm": "wasm32-unknown-unknown"}
LINKER = {"pe": "lld-link", "macho": "ld64.lld", "wasm": "wasm-ld"}
LEAN = {"pe": "PeLinkMain", "macho": "MachoLinkMain", "wasm": "WasmLinkMain"}
TAG = 0x5AFEC0DE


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
            for kind, n in self.files[file]:
                if kind in ("define", "strong"):
                    group = f"discard,{n}" if kind == "define" else f"one_only,{n}"
                    out += [f'.section .data$m,"dw",{group}', f".globl {n}", f"{n}: {number(n)}"]
                else:
                    out += ['.section .data$r,"dw"', *([f".weak {n}", f"{n} = zero"] if kind == "weak use" else []), f".quad {n}"]
            if self.directives.get(file):
                out += ['.section .drectve,"yn"', f'.ascii " {" ".join(self.directives[file])} "']
        elif self.form == "macho":
            out += [".data", ".p2align 3", f".globl _mark_{file}", f"_mark_{file}: {number(None)}"]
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
        return ["--no-entry", "--no-gc-sections", "--allow-undefined", "-o", "out",
                *(a for n in self.roots for a in ("-u", n)), *(a for x in self.line for a in path(x))]

    def link(self, where, linker):
        """The numbers of the definitions in the output, or None if the link fails."""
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
        tag = TAG.to_bytes(4, "little")
        return [self.show(int.from_bytes(data[m.start()-4:m.start()], "little")) for m in re.finditer(tag, data)]

    def show(self, number):
        file, name = list(self.files)[number//16], number % 16
        return file if name == 15 else f"{file}:{self.names[name]}"


def wasm(data):
    """What each function in order returns, or what the function that it calls returns."""
    def number(p):
        value = shift = 0
        while True:
            value |= (data[p] & 127) << shift
            shift += 7
            p += 1
            if data[p-1] < 128:
                return value, p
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
                bodies.append((data[q+1], number(q+2)[0]))  # After the count of locals.
                q += length
        p += size
    def meaning(body, depth=0):
        code, value = body
        if code != 0x10:
            return {0x41: value, 0x00: "trap"}.get(code)
        return ("import" if value < imports else meaning(bodies[value-imports])) if depth == 0 else None
    # The linker's own function for constructors is empty. A linker may share the
    # function that traps among undefined weak names.
    return [("calls", meaning(b)) if b[0] == 0x10 else meaning(b) for b in bodies if b[0] not in (0x0b, 0x00)]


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
    wrong = [name for name in seen if seen[name] != seen["lld"]]
    if isinstance(seen["lld"], str):
        wrong.append("lld")
    return seen["lld"] is not None, wrong, f"seed {seed}: {seen}\n  {case.arguments()}\n  {case.libraries}\n  {case.files}\n  {case.directives}"


def main(form):
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 150
    only = sys.argv[2:]
    linkers = {"lld": Path(os.environ["LLD_DIR"], LINKER[form])}
    if form != "macho":
        linkers["bald"] = Path(os.environ["BALD_DIR"], LINKER[form])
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
    print(f"{len(results)} links load the same members in the same order, {sum(not ok for ok, _, _ in results)} of them refused")
