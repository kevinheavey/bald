"""Change which file defines or uses a name, at random, and compare each incremental link with a full one.

ChangedNames.lean says what a patch must keep: every name means what it means to a full link of the new
inputs, the same sections stay, and each reference that anything can follow leads to the same definition.
The programs here report that themselves. Each function and each table has its file, name and version in
it, and prints which one each of its references reached. Stale addresses thus show in the output. The
symbols, imports, versions and libraries of both files are compared too. A patch may keep another copy of a
COMDAT group than a full link if both are the same: in half of the programs all copies are, and have no file in them.

`patched_link.py` makes the edits that keep every name. The seeds are fixed, so a failure repeats.
"""
import argparse
from collections import Counter
from dataclasses import dataclass, field, replace
import os
from pathlib import Path
import random
import re
import shutil
import struct
import subprocess
import tempfile

HEADER = """
typedef const char *id;
#define HIDDEN __attribute__((visibility("hidden")))
#define GROUP(name) __attribute__((weak, section(".text." #name ",\\"axG\\",@progbits," #name ",comdat#")))
extern void reached(id from, int at, id to, const void *address);
extern void visit(void *const *table);
extern int HIDDEN entered(id me);
"""
RUNTIME = """
static long call(long n, long a, long b, long c) {
  long r; __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c) : "rcx", "r11", "memory"); return r;
}
static char text[1 << 16]; static int used;
static void put(id s) { while (*s && used < (int)sizeof text) text[used++] = *s++; }
static struct { id name; const void *address; } seen[512]; static int count;
void reached(id from, int at, id to, const void *address) {
  char digits[3] = {'0' + at / 10, '0' + at % 10, 0};
  put(from); put(" "); put(digits); put(" "); put(to);
  /* A function or table has one address in the whole program. */
  if (address) {
    int i = 0;
    while (i < count && seen[i].name != to) i++;
    if (i == count && count < 512) { seen[i].name = to; seen[i].address = address; count++; }
    else if (i < count && seen[i].address != address) put(" at another address");
  }
  put("\\n");
}
int entered(id me) {
  static id names[256]; static int known;
  for (int i = 0; i < known; i++) if (names[i] == me) return 1;
  names[known++] = me; return 0;
}
/* A table: its identity, a mark for a visit, the kind of each entry, then the entries. */
void visit(void *const *table) {
  void **t = (void **)table; id kinds = t[2];
  if (t[1]) return;
  t[1] = t;
  for (int i = 0; kinds[i]; i++) {
    void *p = t[3 + i];
    if (!p) reached(t[0], i, "nothing", 0);
    else if (kinds[i] == 'f') reached(t[0], i, ((id (*)(int))p)(1), p);
    else { reached(t[0], i, ((void **)p)[0], p); visit(p); }
  }
}
extern id root(int);
void finish(void) { reached("start", 0, root(1), 0); call(1, 1, (long)text, used); call(60, 0, 0, 0); }
"""
START = """
__asm__(".globl _start\\n_start: xor %ebp,%ebp\\nand $-16,%rsp\\ncall begin\\nhlt");
typedef void (*hook)(void); extern hook __init_array_start[] HIDDEN, __init_array_end[] HIDDEN;
void HIDDEN begin(void) { for (hook *h = __init_array_start; h < __init_array_end; h++) (*h)(); finish(); }
"""
# The loader runs the initializers of a dynamic program's libraries, and nothing here has any of its own.
KINDS = {"static": (["-static"], "-fno-pie"), "static-pie": (["-static", "-pie", "--no-dynamic-linker", "-z", "text"], "-fPIE"),
         "pie": (["-pie"], "-fPIE"), "nopie": ([], "-fno-pie"), "pic": (["-pie"], "-fPIC"), "shared": (["-shared"], "-fPIC")}
OPTIONS = """--gc-sections|--gc-sections|--gc-sections|--export-dynamic|-z now|--icf=all|--no-relax|-Bsymbolic|--as-needed
-z pack-relative-relocs|--build-id=sha1|--no-gc-sections|--dynamic-list=../list|--version-script=../versions
--allow-multiple-definition|--whole-archive|--sort-section=name|-z start-stop-gc|--undefined=f3""".replace("\n", "|").split("|")


@dataclass(frozen=True)
class Reference:
    name: str
    how: str  # "call", "address" or "table"
    weak: bool = False


@dataclass(frozen=True)
class Definition:
    name: str
    table: bool = False
    binding: str = "strong"  # "strong", "weak", "group" or "static"
    view: str = "default"
    version: int = 0
    room: int = 0
    uses: tuple = ()
    shared: bool = False  # Whether all copies of its group are the same code.


@dataclass
class File:
    path: str
    definitions: dict = field(default_factory=dict)
    initializer: tuple = ()
    optimize: str = "-O1"

    def copy(self):
        return replace(self, definitions=dict(self.definitions))


def views(d):
    return "" if d.view == "default" else f'__attribute__((visibility("{d.view}"))) '


def source(file, kinds):
    """The file in C. `kinds` tells for each name of the program whether it is a table."""
    out, declared = [HEADER], set()
    own = file.definitions
    uses = [u for d in own.values() for u in d.uses] + list(file.initializer)
    weak = {u.name for u in uses if u.weak}
    for d in own.values():
        binding = {"strong": "", "weak": "__attribute__((weak)) ", "group": "", "static": "static "}[d.binding]
        out.append(f"{binding}{views(d)}void *{d.name}[];" if d.table and d.binding != "static" else
                   f"static void *{d.name}[{3+len(d.uses)+d.room}];" if d.table else f"{binding}{views(d)}id {d.name}(int);")
        declared.add(d.name)
    for u in uses:
        if u.name not in declared:
            attribute = "__attribute__((weak)) " if u.name in weak else ""
            out.append(f"extern {attribute}void *{u.name}[];" if kinds[u.name] else f"extern {attribute}id {u.name}(int);")
            declared.add(u.name)

    def follow(u, me, k):
        guard = f"if (!{u.name}) reached({me}, {k}, \"nothing\", 0); else " if u.name in weak and u.name not in own else ""
        if kinds[u.name]:
            return f"{guard}{{ reached({me}, {k}, {u.name}[0], {u.name}); visit({u.name}); }}"
        if u.how == "call":
            return f"{guard}reached({me}, {k}, {u.name}(1), 0);"
        return f"{guard}{{ id (*volatile p)(int) = {u.name}; reached({me}, {k}, p(1), (void *)p); }}"

    for d in own.values():
        name = f"{'group' if d.shared else file.path}:{d.name}:{d.version}"
        if d.table:
            how = "".join("t" if kinds[u.name] else "f" for u in d.uses)
            section = f'__attribute__((weak, section(".data.{d.name},\\"awG\\",@progbits,{d.name},comdat#"))) ' if d.binding == "group" else ""
            binding = {"weak": "__attribute__((weak)) ", "static": "static "}.get(d.binding, "")
            entries = "".join(f", (void *){u.name}" for u in d.uses)
            out.append(f'{section}{binding}{views(d)}void *{d.name}[{3+len(d.uses)+d.room}] = {{"{name}", 0, "{how}"{entries}}};')
            continue
        binding = {"weak": "__attribute__((weak)) ", "static": "static ", "group": f"GROUP({d.name}) "}.get(d.binding, "")
        body = "".join(f"\n  {follow(u, 'me', k)}" for k, u in enumerate(d.uses))
        room = f'\n  __asm__ volatile(".skip {d.room*16}, 0x90");' if d.room else ""
        if d.shared:
            # It has no variable of its own, which would be outside of the group.
            out.append(f'{binding}{views(d)}__attribute__((noinline, noclone)) id {d.name}(int go) {{\n  id me = "{name}"; __asm__ volatile("");\n'
                       f'  if (!go || entered(me)) return me;{room}{body}\n  return me;\n}}')
            continue
        out.append(f'{binding}{views(d)}__attribute__((noinline, noclone)) id {d.name}(int go) {{\n  static const char me[] = "{name}"; '
                   f'static char been;\n  __asm__ volatile("");\n  if (!go || been) return me;\n  been = 1;{room}{body}\n  return me;\n}}')
    if file.initializer:
        body = "".join(follow(u, f'"{file.path}:initializer"', k) for k, u in enumerate(file.initializer))
        out.append(f"static __attribute__((constructor)) void initializer(void) {{ {body} }}")
    return "\n".join(out) + "\n"


class Program:
    """The files of a program: objects, members of two archives and two libraries. `f0` to `f11` are functions, `t0` to `t5` tables."""

    names = [f"f{i}" for i in range(12)] + [f"t{i}" for i in range(6)]
    kinds = {n: n[0] == "t" for n in names}

    def __init__(self, r, dynamic):
        self.r = r
        self.files = {}
        # In half of the programs few references keep a definition, and more of them have copies, so that an edit often takes the last one.
        self.sparse = r.random() < .5
        places = ["a.o", "b.o", "c.o", "d.o", "x/m.o", "x/n.o", "x/o.o", "y/p.o", "y/q.o"] + (["1/l.o", "2/l.o"] if dynamic else [])
        for p in places:
            self.files[p] = File(p, optimize=r.choice(["-O0", "-O1", "-O2"]))
        self.files["a.o"].definitions["root"] = Definition("root", uses=tuple(self.reference() for _ in range(4 if self.sparse else 5)))
        for n in self.names:
            if r.random() < .85:
                self.define(r.choice(places), n, "strong" if r.random() < .75 else None)
        for _ in range(10 if self.sparse else 4):
            self.define(r.choice(places), r.choice(self.names), r.choice(["weak", "group", "static"]))
        for p in ("x/n.o", "b.o"):
            if r.random() < .15:
                self.files[p].initializer = (self.reference(),)
        # In half of the programs, the copies of a group are the same code, as C++ requires. A patch may keep any then.
        self.copies = {} if random.Random(r.getstate()[1][0]).random() < .5 else None

    def share(self):
        """Give the copies of each group the code of the one that changed: that of a header changes in all its users."""
        for name in self.names if self.copies is not None else ():
            files = {p: f for p, f in self.files.items() if name in f.definitions}
            for p, f in files.items():
                f.definitions[name] = replace(f.definitions[name], shared=p[0] not in "12" and f.definitions[name].binding == "group")
            files = list(files.values())
            copies = [f.definitions[name] for f in files if f.definitions[name].shared]
            if copies:
                self.copies[name] = next((d for d in copies if d != self.copies.get(name)), copies[0])
                for f in files:
                    if f.definitions[name].shared:
                        f.definitions[name] = self.copies[name]

    def reference(self):
        name = self.r.choice(self.names)
        return Reference(name, "table" if self.kinds[name] else self.r.choice(["call", "call", "address"]), self.r.random() < .15)

    def define(self, place, name, binding=None):
        r = self.r
        if place[0] in "12" and binding in ("static", None):
            binding = "strong"
        uses = tuple(self.reference() for _ in range(r.choice([0, 1, 1, 1, 2] if self.sparse else [0, 1, 1, 2, 3])))
        if place[0] in "12":
            uses = tuple(replace(u, weak=True) for u in uses)
        self.files[place].definitions[name] = Definition(
            name, self.kinds[name], binding or r.choice(["strong", "strong", "weak", "group", "static"]),
            r.choice(["default"]*6 + ["hidden", "protected"]) if place[0] not in "12" and binding != "static" else "default",
            r.randrange(100), 0, uses)

    def snapshot(self):
        return {p: f.copy() for p, f in self.files.items()}

    def edit(self):
        """One random edit, and what it was."""
        r = self.r
        places = [p for p in self.files if self.files[p].definitions]
        place = r.choice(places if r.random() < .3 else [p for p in places if p[0] not in "12"] or places)
        file = self.files[place]
        name = r.choice(list(file.definitions))
        d = file.definitions[name]
        kind = r.choice(["version"]*3 + ["grow"]*2 + ["move"]*4 + ["binding"]*3 + ["second"]*3 + ["remove"]*2 +
                        ["use"]*4 + ["drop"]*4 + ["change"]*2 + ["view"] + ["initializer"])
        if name == "root" and kind in ("move", "binding", "second", "remove", "view"):
            kind = r.choice(["use", "drop", "change"])
        change = lambda **k: file.definitions.__setitem__(name, replace(d, **k))
        if kind == "version":
            change(version=(d.version+1) % 100)
        elif kind == "grow":
            change(room=r.choice([0, 1, 2, 5, 40]))
        elif kind == "move":
            to = r.choice([p for p in self.files if p != place])
            if name in self.files[to].definitions or to[0] in "12" and d.binding == "static":
                return None
            del file.definitions[name]
            self.files[to].definitions[name] = d
            return f"move {name} from {place} to {to}"
        elif kind == "binding":
            to = r.choice([b for b in ("strong", "weak", "group", "static") if b != d.binding and (b != "static" or place[0] not in "12")])
            change(binding=to, view="default" if to == "static" else d.view)
            return f"make {name} in {place} {to}"
        elif kind == "second":
            to = r.choice(list(self.files))
            fresh = r.choice(self.names)
            if fresh in self.files[to].definitions:
                return None
            self.define(to, fresh, r.choice(["weak", "group", "static", "strong"]))
            return f"define {fresh} in {to} too, {self.files[to].definitions[fresh].binding}"
        elif kind == "remove":
            del file.definitions[name]
        elif kind == "use":
            u = self.reference()
            change(uses=d.uses + (replace(u, weak=True) if place[0] in "12" else u,))
            return f"use {u.name} in {name} of {place} ({u.how}{', weak' if u.weak else ''})"
        elif kind == "drop":
            if not d.uses:
                return None
            k = r.randrange(len(d.uses))
            change(uses=d.uses[:k] + d.uses[k+1:])
            return f"no longer use {d.uses[k].name} in {name} of {place}"
        elif kind == "change":
            if not d.uses:
                return None
            k = r.randrange(len(d.uses))
            u = d.uses[k]
            to = replace(u, weak=not u.weak) if r.random() < .5 or u.how == "table" else replace(u, how="call" if u.how == "address" else "address")
            if place[0] in "12" and not to.weak:
                return None
            change(uses=d.uses[:k] + (to,) + d.uses[k+1:])
            return f"use {u.name} in {name} of {place} as {to.how}{', weak' if to.weak else ''}"
        elif kind == "view":
            if d.binding == "static" or place[0] in "12":
                return None
            change(view=r.choice(["default", "hidden", "protected"]))
        elif kind == "initializer":
            if place[0] in "12":
                return None
            file.initializer = () if file.initializer else (self.reference(),)
        return f"{kind} {name} in {place}"


def symbols(path, dynamic):
    """What the file says about names: its symbols, and what its loader has to find."""
    raw = path.read_bytes()
    at, count, names = struct.unpack_from("<Q", raw, 40)[0], *struct.unpack_from("<HH", raw, 60)
    heads = [struct.unpack_from("<IIQQQQIIQQ", raw, at+64*i) for i in range(count)]
    text = lambda table, i: raw[heads[table][4]+i:raw.index(b"\0", heads[table][4]+i)].decode()
    label = [text(names, h[0]) for h in heads]
    rows, needed = [], []
    versions = {}
    for h in heads:
        if h[1] == 0x6ffffffe:  # The versions that it needs, by index.
            entry = h[4]
            for _ in range(h[7]):
                _, n, file, aux, following = struct.unpack_from("<HHIII", raw, entry)
                a = entry + aux
                for _ in range(n):
                    _, _, index, name, step = struct.unpack_from("<IHHII", raw, a)
                    versions[index & 0x7fff] = text(h[6], file) + ":" + text(h[6], name)
                    a += step
                entry += following
    ver = next((h for h in heads if h[1] == 0x6fffffff), None)
    for h in heads:
        if h[1] == (11 if dynamic else 2):
            for k in range(1, h[5]//24):
                name, info, other, section, _, _ = struct.unpack_from("<IBBHQQ", raw, h[4]+24*k)
                where = "undefined" if section == 0 else "absolute" if section == 0xfff1 else label[section].replace(".bald.", ".")
                # A patch names a jump that it left at the old address of a function.
                if info & 15 in (3, 4) or not dynamic and text(h[6], name).startswith("_ZThn0_"):
                    continue
                index = struct.unpack_from("<H", raw, ver[4]+2*k)[0] & 0x7fff if dynamic and ver else 0
                rows.append((text(h[6], name), info >> 4, info & 15, other & 3, where, versions.get(index, "")))
        if h[1] == 6 and dynamic:
            for k in range(h[5]//16):
                tag, value = struct.unpack_from("<qQ", raw, h[4]+16*k)
                if tag in (1, 14, 0x6ffffffb, 30):
                    needed.append((tag, text(h[6], value) if tag in (1, 14) else value))
    return Counter(rows), needed


class Session:
    def __init__(self, seed, linker, work):
        self.r = r = random.Random(seed)
        self.work, self.linker, self.history = work, linker, None
        self.kind, self.mode = r.choice(list(KINDS)), r.choice(["ld.bfd", "ld.lld"])
        self.dynamic = not self.kind.startswith("static")
        self.program = Program(r, self.dynamic)
        self.compiled, self.log = {}, []
        for d in ("warm", "cold", "x", "y", "1", "2"):
            (work / d).mkdir()
        (work / self.mode).symlink_to(linker)
        (work / "list").write_text("{ f0; f1; f2; t0; };\n")
        (work / "versions").write_text("V1 { global: root; f0; f1; f2; f3; t0; t1; }; V2 { global: f*; local: t5; } V1;\n"
                                       if r.random() < .5 else "{ global: root; f0; f1; t0; local: *; };\n")
        options = [w for o in dict.fromkeys(r.choice(OPTIONS) for _ in range(r.choice([1, 2, 2, 3, 4]))) for w in o.split()]
        if self.mode == "ld.lld" and "-Bsymbolic" not in options and r.random() < .1:
            options.append("-Bsymbolic-functions")
        if self.dynamic and r.random() < .85:
            # As compilers ask. With the older table, a patch cannot drop an import or an export.
            options.append("--hash-style=gnu")
        flags, self.pic = KINDS[self.kind]
        body = HEADER + RUNTIME + ("" if self.kind == "shared" else START)
        self.compile("main.o", body, "-O1")
        archives = ["../x.a", "../y.a"]
        if r.random() < .3:
            archives = ["--start-group", *archives, "--end-group"]
        inputs = ["../main.o", "../a.o", "../b.o", archives, "../c.o", "../d.o"]
        if r.random() < .5:
            inputs = ["../main.o", "../a.o", "../b.o", "../c.o", "../d.o", archives]
        libraries = [["../lib1.so"], ["../lib2.so"]] if self.dynamic else []
        for library in libraries:
            inputs.insert(r.randrange(2, len(inputs)+1), library)
        flat = [w for i in inputs for w in (i if isinstance(i, list) else [i])]
        loader = ["--dynamic-linker=/lib64/ld-linux-x86-64.so.2"] if self.dynamic and self.kind != "shared" else []
        self.versioned = r.random() < .4
        self.command = [str(work / self.mode), *flags, *loader, "-m", "elf_x86_64", "--eh-frame-hdr", *options, "--no-fork", "--threads=1", "--stats",
                        "--incremental", "-rpath", str(work), "-o", "out", *flat]
        if self.kind == "shared":
            # Every symbol the library lacks comes from the program that loads it, or stays weak.
            self.compile("driver.o", '__asm__(".globl _start\\n_start: xor %ebp,%ebp\\nand $-16,%rsp\\ncall finish\\nhlt");', "-O1")

    def compile(self, name, text, optimize):
        key = (text, optimize)
        if self.compiled.get(name) == key:
            return
        done = subprocess.run(["gcc", "-w", "-ffreestanding", "-fno-stack-protector", "-ffunction-sections", "-fdata-sections",
                               "-fasynchronous-unwind-tables", "-fcf-protection=none", optimize,
                               "-fPIC" if name[0] in "12" else self.pic, "-x", "c", "-c", "-", "-o", self.work / name], input=text, text=True, capture_output=True)
        if done.returncode:
            raise SystemExit(f"gcc refused {name}:\n{done.stderr}\n{text}")
        self.compiled[name] = key

    def build(self):
        before = dict(self.compiled)
        self.program.share()
        for path, file in self.program.files.items():
            self.compile(path, source(file, self.program.kinds), file.optimize)
        fresh = {p for p in self.compiled if self.compiled[p] != before.get(p)}
        for a in "xy":
            if any(p[0:2] == a + "/" for p in fresh) or not (self.work / f"{a}.a").exists():
                (self.work / f"{a}.a").unlink(missing_ok=True)
                members = [p for p in self.program.files if p.startswith(a + "/")]
                subprocess.run(["ar", "rcsD", f"{a}.a", *members], cwd=self.work, check=True)
        if self.dynamic:
            for n in "12":
                if f"{n}/l.o" in fresh:
                    script = []
                    if self.versioned:
                        (self.work / f"{n}.map").write_text(f"L{n} {{ global: *; }};\n")
                        script = [f"--version-script={n}.map"]
                    # The library refers to the program's `reached` and `visit`.
                    subprocess.run(["ld.bfd", "-shared", "-o", f"lib{n}.so", f"-hlib{n}.so", *script, f"{n}/l.o"], cwd=self.work, check=True, capture_output=True)

    def forget(self, side):
        for path in self.work.glob(f"{side}.cache*"):
            shutil.rmtree(path) if path.is_dir() else path.unlink()
        (self.work / side / "out").unlink(missing_ok=True)

    def link(self, side):
        if side == "cold":
            self.forget(side)
        env = dict(os.environ, BALD_CACHE=str(self.work / f"{side}.cache"), BALD_INTERNAL_REPLACE_SPACING="0", DEBUGINFOD_URLS="")
        done = subprocess.run(self.command, cwd=self.work / side, env=env, text=True, capture_output=True, errors="replace", timeout=120)
        route = re.search(r"bald: (patch|replace|null)-link:", done.stderr)
        self.errors = done.stderr
        if done.returncode < 0 or "panicked" in done.stderr:
            raise AssertionError(f"the linker crashed: {done.stderr}")
        return "refused" if done.returncode else route[1] if route else "full"

    def run_(self, side):
        out = self.work / side / "out"
        if self.kind == "shared":
            shutil.copy(out, self.work / side / "libout.so")
            done = subprocess.run(["ld.bfd", "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-rpath", f"{self.work / side}:{self.work}", "-o", "run", "../driver.o",
                                   "libout.so", "--allow-shlib-undefined"], cwd=self.work / side, text=True, capture_output=True)
            if done.returncode:
                return "driver: " + done.stderr, 0
            out = self.work / side / "run"
        try:
            done = subprocess.run([out], text=True, capture_output=True, errors="replace", timeout=10)
        except subprocess.TimeoutExpired:
            return "does not end", 0
        return done.stdout + done.stderr.replace(f"/{side}/", "/"), done.returncode

    def repair(self):
        """Change what the linker complained of, so that the first version links."""
        files = self.program.files
        names = sorted(set(re.findall(r"\b([ft]\d+)\b", self.errors)))
        for name in names:
            owners = [p for p, f in files.items() if name in f.definitions]
            strong = [p for p in owners if files[p].definitions[name].binding == "strong" and p[0] not in "12"]
            for p in strong[1:]:
                del files[p].definitions[name]
            if not strong:
                for p in owners:
                    if files[p].definitions[name].view != "default" or files[p].definitions[name].binding == "static":
                        del files[p].definitions[name]
                self.program.define(self.r.choice("abcd") + ".o", name, "strong")
        if not names:
            self.program = Program(self.r, self.dynamic)

    def compare(self, route, counts):
        (warm, a), (cold, b) = self.run_("warm"), self.run_("cold")
        # In a library, a patch keeps looking up at the start a name whose address an object took before. A full link leaves
        # a name that is only called until the call. It shows only if nothing at all defines the name (link-cache.md).
        eager = self.kind == "shared" and a == 127 and "symbol lookup error" in warm
        counts["libraries that still look up a name that nothing defines"] += eager and b != 127
        if (warm, a) != (cold, b) and not a == b == 127 and not eager:
            mine, other = warm.splitlines(), cold.splitlines()
            raise AssertionError(f"the program behaves differently ({a}, {b}):\n" + "\n".join(
                [f"- patch {l}" for l in mine if l not in other][:12] + [f"+ full  {l}" for l in other if l not in mine][:12]))
        counts["programs that ran"] += b == 0
        for dynamic in (True, False):
            (one, first), (two, second) = symbols(self.work / "warm/out", dynamic), symbols(self.work / "cold/out", dynamic)
            table = "dynamic" if dynamic else "static"
            if first != second:
                raise AssertionError(f"other libraries: {first} and {second}")
            for sign, rows in (("patch", one-two), ("full", two-one)):
                for row in rows:
                    counts[f"{table}: only in {sign}: {row[1:]}"] += 1
                    self.odd.append((route, table, sign, row))

    def run(self, steps, counts):
        self.odd = []
        for _ in range(30):
            self.build()
            if self.link("cold") != "refused":
                break
            counts["first versions refused"] += 1
            self.repair()
        states = [self.program.snapshot()]
        for step in range(steps+1):
            if step:
                before = self.program.snapshot()
                if self.r.random() < .12:
                    self.program.files = {p: f.copy() for p, f in self.r.choice(states).items()}
                    edits = ["go back"]
                else:
                    edits = [e for _ in range(self.r.choice([1, 1, 1, 2, 3])) if (e := self.program.edit())]
                self.log.append("; ".join(edits))
                self.build()
            old = (self.work / "warm/out").read_bytes() if (self.work / "warm/out").exists() else None
            warm = self.link("warm")
            said = self.errors
            cold = self.link("cold")
            counts[warm] += 1
            counts[f"links: {self.kind} {self.mode[3:]} {warm}"] += 1
            if step and len(edits) == 1:
                counts[f"edits: {edits[0].split()[0]} {warm}"] += 1
            if self.history:
                shutil.copytree(self.work, self.history / str(step), ignore=shutil.ignore_patterns("*.map", "driver.o"), symlinks=True)
                (self.history / str(step) / "said").write_text(f"{self.log[-1:]}\n{said}")
                (self.history / "command").write_text(" ".join(self.command[1:]).replace(str(self.work), "."))
            self.log[-1:] = [f"{self.log[-1]} [{warm}]"] if self.log else []
            if (warm == "refused") != (cold == "refused"):
                raise AssertionError(f"the incremental link was {warm} and the full link {cold}\n{said if warm == 'refused' else self.errors}")
            if cold == "refused":
                if step:
                    self.program.files = before
                    self.log[-1] += " and undo it"
                    self.build()
                    continue
                counts["programs refused"] += 1
                return
            states.append(self.program.snapshot())
            if warm == "full" and (why := re.search(r"bald: incremental re-place (?:declined|not tried): (.*)", said)):
                counts["why: " + re.sub(r"\b[ft]\d+\b|\S*/\S+", "_", why[1])[:150]] += 1
            self.compare(warm, counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--first", type=int, default=0, help="the first seed")
    parser.add_argument("--programs", type=int, default=40)
    parser.add_argument("--steps", type=int, default=12)
    parser.add_argument("--keep", type=Path, help="leave the files of a failure here, and go on")
    parser.add_argument("--history", type=Path, help="keep the inputs and outputs of every step here")
    parser.add_argument("--odd", action="store_true", help="list the symbols that differ")
    args = parser.parse_args()
    counts, failures = Counter(), 0
    for seed in range(args.first, args.first + args.programs):
        with tempfile.TemporaryDirectory(prefix="changed-names-") as folder:
            session = Session(seed, args.linker.resolve(), Path(folder))
            session.history = args.history and args.history / str(seed)
            try:
                session.run(args.steps, counts)
            except AssertionError as error:
                failures += 1
                told = f"seed {seed}: {error}\nafter:\n  " + "\n  ".join(session.log) + f"\n{' '.join(session.command)}"
                if args.keep is None:
                    raise SystemExit(told) from None
                shutil.copytree(folder, args.keep / str(seed), dirs_exist_ok=True)
                (args.keep / str(seed) / "failure").write_text(told + "\n")
                print(f"seed {seed}: {str(error)[:400]}\n  last: {session.log[-1] if session.log else ''}", flush=True)
            if args.odd:
                print(f"at {seed}", flush=True)
                for row in session.odd:
                    print(seed, *row, flush=True)
    print(*(f"{n:6} {what}" for what, n in sorted(counts.items(), key=lambda x: (x[0][:4], -x[1]))), sep="\n")
    if failures:
        raise SystemExit(f"{failures} programs differ")
    if counts["replace"] < args.programs:
        raise SystemExit("too few links were patched for this to say much")


if __name__ == "__main__":
    main()
