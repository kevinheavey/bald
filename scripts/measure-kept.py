#!/usr/bin/env python3
"""Which unreferenced parts of objects each linker keeps with -dead_strip."""
import os, platform, re, struct, subprocess, sys
from pathlib import Path

MAC = platform.system() == "Darwin"
WORK = Path(sys.argv[1]).absolute(); WORK.mkdir(parents=True, exist_ok=True)
SDK = str(Path(sys.argv[2]).absolute())
LINKERS = [a.split("=", 1) for a in sys.argv[3:]]

def sh(*a, **k): return subprocess.run([str(x) for x in a], capture_output=True, text=True, **k)
def must(*a, **k):
    r = sh(*a, **k)
    if r.returncode: sys.exit(f"{a}\n{r.stdout}{r.stderr}")
    return r.stdout

# name: (section, what it holds)
PTR = "\t.quad _t_{n}\n"
KINDS = {
    "regular": ("__DATA,__old,regular", PTR),
    "literalpointers": ("__DATA,__lits,literal_pointers", PTR),
    "nonlazy": ("__DATA,__nlp,non_lazy_symbol_pointers", "\t.indirect_symbol _t_{n}\n\t.quad 0\n"),
    "cfstring": ("__DATA,__cfstring,regular", "\t.quad _t_{n}\n\t.quad 1992\n\t.quad _t_{n}\n\t.quad 3\n"),
    "classrefs": ("__DATA,__objc_classrefs,regular", PTR),
    "superrefs": ("__DATA,__objc_superrefs,regular", PTR),
    "interposing": ("__DATA,__interpose,interposing", "\t.quad _t_{n}\n\t.quad _puts\n"),
    "threadinit": ("__DATA,__thread_init,thread_local_init_function_pointers", PTR),
    "modinit": ("__DATA,__mod_init_func,mod_init_funcs", PTR),
}
# Lists that the runtime reads get real classes, below.
LISTS = {k: (f"__DATA,__objc_{k},regular", PTR) for k in ("catlist", "nlcatlist", "classlist", "nlclslist")}

def pin(path):
    """Set S_ATTR_NO_DEAD_STRIP on the first section that isn't __text. Assemblers ignore it for some types."""
    b = bytearray(path.read_bytes()); at = 32
    for _ in range(struct.unpack_from("<I", b, 16)[0]):
        cmd, size = struct.unpack_from("<II", b, at)
        if cmd == 0x19:
            for i in range(struct.unpack_from("<I", b, at + 64)[0]):
                s = at + 72 + 80 * i
                if not b[s:s + 16].startswith(b"__text\0"):
                    struct.pack_into("<I", b, s + 64, struct.unpack_from("<I", b, s + 64)[0] | 0x10000000)
        at += size
    path.write_bytes(b)

def objects(arch, d):
    cc = ["clang", "-c", "-w"] + (["-arch", arch, "-mmacosx-version-min=13.0"] if MAC else [f"--target={arch}-apple-macos13.0"])
    (d / "main.c").write_text("int main(void) { return 0; }\n")
    must(*cc, "main.c", "-o", "main.o", cwd=d)
    ret = "\tret\n"
    for sub in (False, True):
        for pinned in (False, True):
            for n, (section, body) in {**KINDS, **LISTS}.items():
                stem = f"{n}-{'sub' if sub else 'old'}{'-pinned' if pinned else ''}"
                section_ = section
                (d / f"{stem}.s").write_text(f"\t.section {section_}\n\t.p2align 3\n{'_h_' + n + ':' + chr(10) if sub else ''}{body.format(n=n)}" + ("\t.subsections_via_symbols\n" if sub else ""))
                r = sh(*cc, f"{stem}.s", "-o", f"{stem}.o", cwd=d)
                if r.returncode: print("cannot assemble", stem, r.stderr.splitlines()[0]); continue
                if pinned: pin(d / f"{stem}.o")
                (d / f"{stem}-t.s").write_text(f"\t.text\n\t.private_extern _t_{n}\n\t.globl _t_{n}\n\t.p2align 2\n_t_{n}:\n{ret}\t.subsections_via_symbols\n")
                must(*cc, f"{stem}-t.s", "-o", f"{stem}-t.o", cwd=d)
                yield stem, [f"{stem}.o", f"{stem}-t.o"], f"_t_{n}"
    # Symbols.
    for n, glob, desc in [("local-0x10", False, 0x10), ("global-0x10", True, 0x10), ("local-0x20", False, 0x20), ("local-plain", False, 0), ("global-plain", True, 0)]:
        g = "\t.globl _held\n" if glob else ""
        (d / f"{n}.s").write_text(f"\t.data\n{g}\t.p2align 3\n_held:\n\t.quad _t_sym\n" + (f"\t.desc _held, {desc}\n" if desc else "") + "\t.subsections_via_symbols\n")
        r = sh(*cc, f"{n}.s", "-o", f"{n}.o", cwd=d)
        if r.returncode: print("cannot assemble", n, r.stderr.splitlines()[0]); continue
        (d / f"{n}-t.s").write_text(f"\t.text\n\t.private_extern _t_sym\n\t.globl _t_sym\n\t.p2align 2\n_t_sym:\n{ret}\t.subsections_via_symbols\n")
        must(*cc, f"{n}-t.s", "-o", f"{n}-t.o", cwd=d)
        yield n, [f"{n}.o", f"{n}-t.o"], "_t_sym"

NM = "nm" if MAC else "llvm-nm"
sdk_version = must("xcrun", "--show-sdk-version").strip() if MAC else "13.0"
for arch in ("arm64", "x86_64"):
    d = WORK / arch; d.mkdir(exist_ok=True)
    print(f"== {arch}: " + " ".join(n for n, _ in LINKERS))
    for stem, files, marker in objects(arch, d):
        row, notes = [], []
        for name, path in LINKERS:
            out = d / f"{stem}.{name}.out"
            r = sh(*path.split(), "-arch", arch, "-platform_version", "macos", "13.0", sdk_version, "-syslibroot", SDK, "-dead_strip", "main.o", *files, "-lSystem", "-o", out, cwd=d)
            if r.returncode: row.append("REFUSED"); notes.append(f"  {stem} {name}: " + " | ".join(l for l in r.stderr.strip().splitlines() if "deprecated" not in l)[:260]); continue
            row.append("kept" if marker in must(NM, out).split() else "dropped")
        print(f"{stem:28} " + " ".join(f"{x:8}" for x in row), *notes, sep="\n" if notes else " ", flush=True)

# Real classes: does the runtime find a class and a category from an old object?
SOURCES = {
    "quiet.m": "__attribute__((objc_root_class)) @interface Quiet { void *isa; } + (int)speak; @end\n@implementation Quiet + (int)speak { return 1; } @end\n",
    "loud.m": "__attribute__((objc_root_class)) @interface Loud { void *isa; } + (int)speak; @end\n@implementation Loud + (int)speak { return 1; } @end\n",
    "extra.m": "__attribute__((objc_root_class)) @interface Loud { void *isa; } @end\n@interface Loud (Extra) + (int)extra; @end\n@implementation Loud (Extra) + (int)extra { return 1; } @end\n",
    "classes.m": """#include <stdio.h>
#include <objc/runtime.h>
__attribute__((objc_root_class)) @interface Loud { void *isa; } + (int)speak; @end
int main(void) {
    printf("class %s, category %s %d\\n", objc_getClass("Quiet") ? "found" : "missing",
           class_getClassMethod(objc_getClass("Loud"), sel_registerName("extra")) ? "found" : "missing", [Loud speak]);
    return 0;
}
""",
}
for arch in (platform.machine(),) if MAC else ():
    d = WORK / f"{arch}-classes"; d.mkdir(exist_ok=True)
    cc = ["clang", "-w", "-arch", arch, "-mmacosx-version-min=13.0", "-isysroot", SDK]
    for name, text in SOURCES.items(): (d / name).write_text(text)
    for stem in ("loud", "classes"): must(*cc, "-c", f"{stem}.m", "-o", f"{stem}.o", cwd=d)
    for sub in ("old", "sub"):
        for pinned in ("pinned", "unpinned"):
            files = []
            for stem in ("quiet", "extra"):
                text = must(*cc, "-S", f"{stem}.m", "-o", "-", cwd=d)
                if pinned == "unpinned": text = text.replace(",no_dead_strip", "")
                out = f"{stem}-{sub}-{pinned}"
                (d / f"{out}.s").write_text(text); must(*cc, "-c", f"{out}.s", "-o", f"{out}.o", cwd=d); files.append(f"{out}.o")
                if sub == "old":
                    # As an older compiler left it: no promise that the sections may be cut.
                    o = d / f"{out}.o"; b = bytearray(o.read_bytes()); struct.pack_into("<I", b, 24, struct.unpack_from("<I", b, 24)[0] & ~0x2000); o.write_bytes(b)
            for name, path in LINKERS:
                out = d / f"{sub}-{pinned}.{name}.out"
                r = sh(*path.split(), "-arch", arch, "-platform_version", "macos", "13.0", sdk_version, "-syslibroot", SDK, "-dead_strip", "classes.o", "loud.o", *files, "-lobjc", "-lSystem", "-o", out, cwd=d)
                if r.returncode: print("classes", arch, sub, pinned, name, "REFUSED", ' | '.join(l for l in r.stderr.strip().splitlines() if 'deprecated' not in l)[:700]); continue
                sh("codesign", "-s", "-", out)
                r = sh(out); print("classes", arch, sub, pinned, name, r.returncode, r.stdout.strip(), r.stderr[-200:], flush=True)
