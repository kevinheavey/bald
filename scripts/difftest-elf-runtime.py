#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Randomized runtime differential testing of ELF links on nine architectures.

Each seed generates a small C program of one *family*, compiles it once per
target, links it with GNU ld, the pinned LLD, and Bald in both personalities
(`ld.bfd` and `ld.lld`), runs every output (under qemu-user off the host), and
compares what the programs print:

  thunks   functions spread across output sections placed around the target's
           branch range (`--section-start`), calling each other directly, by
           tail call and through pointers. The oracle is the same program
           linked with everything in `.text`.
  dynamic  an executable and up to three shared libraries: interposition,
           copy relocations, symbol versions, protected and hidden visibility,
           IFUNC, TLS across modules, weak undefined symbols, function-pointer
           equality, `-z now`, `--as-needed`, hash styles, `-Bsymbolic`.
  tls      TLS arrays aligned up to 256 bytes, read across files through every
           TLS model and TLS descriptors, checked for alignment and run in three
           threads; IFUNC address equality; optional `-r` of some objects first.
  init     constructors and destructors with priorities, `.init_array`,
           `.fini_array`, `.ctors`, `.dtors` and `.preinit_array` entries, and
           pointers into merged strings and constants with addends.
  relax    RISC-V only (RV64 and RV32): assembly whose calls, data, TLS and
           absolute addresses sit at the limits linker relaxation tests, linked
           directly, through `-r`, and by a script with SUBALIGN. The program
           checks every value and alignment itself and exits with the number of
           the first check that fails.

Executables are linked static, static-pie, PIE or non-PIE, or with part of the
program in a shared library. Every module of one program is linked by the same
linker.

Verdicts. Bald as ld.bfd must print what GNU ld's program prints. Bald as
ld.lld must print what either reference's program prints, or refuse a link
that LLD refuses: where GNU ld and LLD disagree both are real linker
behaviour, and Bald's LLD personality follows GNU ld on purpose in places (it
runs `.ctors`, which LLD drops). A seed whose GNU
ld program fails, or whose oracle and GNU ld disagree, is skipped. ppc64 is
ELFv1, which LLD does not link, so it is checked in the GNU personality only.
A `relax` program that GNU ld's plain link runs correctly must also run when Bald
links it with the seed's options, whatever GNU ld makes of them (it can refuse
its own `-r` output); Bald as ld.lld may refuse what LLD refuses.
Static-pie needs the target's `rcrt1.o`; without it those seeds are skipped.

A failing seed keeps WORK/TARGET/FAMILY/SEED with the sources, `commands.sh`
and `REPRO.txt`; rerun one seed with `--target T --family F --seed S --seeds 1`.
The same seed generates the same program on every host.

Usage:
  difftest-elf-runtime.py [WORK] [--target all|x86_64,aarch64,...] [--family all|thunks,...]
                          [--seeds N] [--seed FIRST] [--jobs N] [--bald PATH] [--gnu-prefix DIR] [--keep]

GNU ld 2.44 comes from DIR/binutils-2.44*/ (`scripts/build-gnu-ld.sh`,
default /opt/bald-test); a target without it uses `PREFIX-ld` from PATH.
LLD is the pinned toolchain's (`scripts/reference_lld.py`).
"""

import argparse
import concurrent.futures
import os
import random
import shlex
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

from reference_lld import reference_lld
from script_support import nothing_checked

ROOT = Path(__file__).resolve().parent.parent
os.environ["BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL"] = "0"  # compare links without incremental slack

# --------------------------------------------------------------------------- targets


@dataclass(frozen=True)
class Target:
    name: str
    prefix: str  # cross tool prefix; empty for the host
    qemu: str | None
    gnu: str | None  # GNU ld 2.44 under --gnu-prefix; None: use PREFIX-ld from PATH
    lld: bool = True  # LLD links this target
    text_base: int = 0x400000  # .text address of a non-PIE executable
    far: tuple[int, ...] = ()  # distances from .text that probe the branch range
    cflag_variants: tuple[tuple[str, ...], ...] = ((),)
    tls_dialects: tuple[str, ...] = ("",)
    families: tuple[str, ...] = ("thunks", "dynamic", "tls", "init")
    bits: int = 64  # word size, for the families written in assembly

    @property
    def cc(self) -> str:
        return self.prefix + "gcc"

    @property
    def sysroot(self) -> str | None:
        return f"/usr/{self.prefix[:-1]}" if self.prefix else None


TARGETS = {
    t.name: t
    for t in (
        Target("x86_64", "", None, "binutils-2.44/bin/ld", far=(0x100000, 0x1000000, 0x10000000, 0x7FF00000),
               tls_dialects=("", "-mtls-dialect=gnu2")),
        Target("aarch64", "aarch64-linux-gnu-", "aarch64",
               "binutils-2.44-aarch64-linux-gnu/bin/aarch64-linux-gnu-ld",
               far=(0x100000, 0x7F00000, 0x7FF0000, 0x8000000, 0x8010000, 0x10000000, 0x20000000),
               tls_dialects=("", "-mtls-dialect=trad")),
        Target("arm", "arm-linux-gnueabihf-", "arm", None, text_base=0x10000,
               far=(0x100000, 0xFF0000, 0x1000000, 0x1010000, 0x1FF0000, 0x2000000, 0x2010000, 0x4000000),
               cflag_variants=(("-mthumb",), ("-marm",), ("-marm", "-mno-thumb-interwork"))),
        Target("ppc", "powerpc-linux-gnu-", "ppc", "binutils-2.44-cross/bin/powerpc-linux-gnu-ld",
               text_base=0x10000000, far=(0x100000, 0x1FF0000, 0x2000000, 0x2010000, 0x4000000)),
        Target("ppc64", "powerpc64-linux-gnu-", "ppc64", "binutils-2.44-cross/bin/powerpc64-linux-gnu-ld",
               lld=False, text_base=0x10000000, far=(0x100000, 0x1FF0000, 0x2000000, 0x2010000, 0x4000000)),
        Target("ppc64le", "powerpc64le-linux-gnu-", "ppc64le", None,
               text_base=0x10000000, far=(0x100000, 0x1FF0000, 0x2000000, 0x2010000, 0x4000000)),
        Target("riscv64", "riscv64-linux-gnu-", "riscv64",
               "binutils-2.44-riscv64-linux-gnu/bin/riscv64-linux-gnu-ld",
               text_base=0x10000, far=(0xFF000, 0x100000, 0x101000, 0x200000, 0x8000000, 0x7FF00000),
               families=("thunks", "dynamic", "tls", "init", "relax")),
        # Freestanding programs only: the RV64 toolchain has no RV32 C library.
        Target("riscv32", "riscv64-linux-gnu-", "riscv32",
               "binutils-2.44-riscv64-linux-gnu/bin/riscv64-linux-gnu-ld", families=("relax",), bits=32),
        Target("s390x", "s390x-linux-gnu-", "s390x", "binutils-2.44-cross/bin/s390x-linux-gnu-ld",
               text_base=0x1000000, far=(0x100000, 0x1000000, 0x10000000)),
    )
}


def gnu_ld(target: Target, gnu_prefix: Path) -> str | None:
    if target.gnu and (gnu_prefix / target.gnu).is_file():
        return str(gnu_prefix / target.gnu)
    return shutil.which(target.prefix + "ld")


def qemu(target: Target) -> list[str]:
    if target.qemu is None:
        return []
    for name in (f"qemu-{target.qemu}", f"qemu-{target.qemu}-static"):
        if path := shutil.which(name):
            return [path, "-L", target.sysroot]
    return []


def missing(target: Target, gnu_prefix: Path) -> list[str]:
    absent = [tool for tool in (target.cc,) if shutil.which(tool) is None]
    if gnu_ld(target, gnu_prefix) is None:
        absent.append(target.prefix + "ld")
    if target.qemu and not qemu(target):
        absent.append(f"qemu-{target.qemu}")
    if target.sysroot and not os.path.isdir(target.sysroot):
        absent.append(target.sysroot)
    return absent


def has_static_pie(target: Target) -> bool:
    found = subprocess.run([target.cc, "-print-file-name=rcrt1.o"], capture_output=True, text=True).stdout.strip()
    return os.path.isabs(found) and os.path.isfile(found)


# --------------------------------------------------------------------------- programs


@dataclass
class Unit:
    name: str
    source: str
    cflags: list[str]
    suffix: str = "c"

    @property
    def file(self) -> str:
        return f"{self.name}.{self.suffix}"


@dataclass
class Module:
    name: str
    units: list[str]
    shared: bool = False
    ldflags: list[str] = field(default_factory=list)
    deps: list[str] = field(default_factory=list)
    layout: list[str] = field(default_factory=list)  # left out of the oracle link
    partial: int = 0  # combine this many leading units with `ld -r` first; not for an oracle
    lld_layout: list[str] = field(default_factory=list)  # more layout flags, for the lld flavor only

    @property
    def output(self) -> str:
        return f"lib{self.name}.so" if self.shared else "a.out"


@dataclass
class Program:
    units: list[Unit]
    modules: list[Module]  # the executable last
    files: dict[str, str] = field(default_factory=dict)  # version scripts and the like
    checked: bool = False  # the program verifies itself, so any success is the right answer

    def static_pie(self) -> bool:
        return any("-static-pie" in m.ldflags for m in self.modules)


EXEC_MODES = ("static", "static-pie", "pie", "no-pie")


def mode_flags(mode: str) -> list[str]:
    return {"static": ["-static"], "static-pie": ["-static-pie"], "pie": ["-pie"], "no-pie": ["-no-pie"]}[mode]


def pic_flag(mode: str) -> str:
    return "-fno-pic" if mode in ("static", "no-pie") else "-fPIC"


def split_shared(r: random.Random, units: list[str], mode: str, flags: list[str]) -> list[Module]:
    """One executable, or (mode "shared") a library holding the leading units and a PIE using it."""
    if mode != "shared":
        return [Module("exe", units, ldflags=mode_flags(mode) + flags)]
    cut = r.randint(1, len(units) - 1)
    return [Module("s", units[:cut], shared=True, ldflags=flags),
            Module("exe", units[cut:], ldflags=["-pie"] + flags, deps=["s"])]


# --------------------------------------------------------------------------- family: thunks


def gen_thunks(r: random.Random, t: Target) -> Program:
    nsec = r.randint(1, min(3, len(t.far)))
    n = r.randint(6, 16)
    home = [r.randint(0, nsec) for _ in range(n)]  # 0: .text, k: .far<k>
    decls = [f"u f{i}(u);" for i in range(n)]
    defs = []
    for i in range(n):
        attr = f'__attribute__((noinline, section(".far{home[i]}")))' if home[i] else "__attribute__((noinline))"
        if r.random() < 0.3:
            attr = attr.replace("noinline", "noinline, used") + " static"
            decls[i] = f"static u f{i}(u);"
        body = [f"  u a = x * {r.randint(3, 99)} + {r.randint(0, 99)};"]
        callees = list(range(i + 1, n))
        for _ in range(r.randint(0, 2)):
            if callees:
                body.append(f"  a ^= f{r.choice(callees)}(a & 1023);")
        if r.random() < 0.15:
            body.append('  if ((a & 255) == 7) printf("hit %lu\\n", a);')
        if r.random() < 0.3:
            body.append("  sink = a;")
        if callees and r.random() < 0.4:
            body.append(f"  if (a & 1) return f{r.choice(callees)}(a >> 1);")
        defs.append(f"{attr} u f{i}(u x) {{\n" + "\n".join(body) + "\n  return a;\n}")
    table = ", ".join(f"f{r.randrange(n)}" for _ in range(r.randint(1, 5)))
    source = "\n".join(
        ["#include <stdio.h>", "typedef unsigned long u;", "typedef u (*fp)(u);", *decls, "static volatile u sink;", *defs,
         f"static fp const table[] = {{ {table} }};",
         "int main(void) {\n  u s = 0;\n  for (u k = 0; k < 4; k++) s = s * 31 + f0(k);\n"
         "  for (unsigned i = 0; i < sizeof table / sizeof *table; i++) s = s * 7 + table[i](s & 255);\n"
         '  printf("%lu\\n", s);\n  return 0;\n}']) + "\n"
    mode = r.choice(EXEC_MODES)
    variant = list(r.choice(t.cflag_variants))
    cflags = [r.choice(["-O0", "-O1", "-O2", "-Os"]), "-fno-pie" if mode in ("static", "no-pie") else "-fPIE", *variant]
    starts = [t.text_base + d for d in sorted(r.sample(t.far, k=nsec))]
    layout = [f"-Wl,--section-start=.far{k + 1}={a:#x}" for k, a in enumerate(starts)]
    exe = Module("exe", ["p"], ldflags=mode_flags(mode) + variant, layout=layout)
    return Program([Unit("p", source, cflags)], [exe])


# --------------------------------------------------------------------------- family: dynamic


def gen_dynamic(r: random.Random, t: Target) -> Program:
    nlib = r.randint(1, 3)
    tls = r.random() < 0.8
    opt = r.choice(["-O0", "-O1", "-O2"])
    gc = r.random() < 0.3
    sections = ["-ffunction-sections", "-fdata-sections"] if gc else []
    units, modules, files, libs = [], [], {}, []
    for i in range(nlib):
        deps = [j for j in range(i) if r.random() < 0.6]
        protected = r.random() < 0.3
        ifunc = r.random() < 0.4
        versioned = r.random() < 0.3
        s = ["#include <stdint.h>", "typedef unsigned long u;",
             f"u lv{i}[{r.choice([1, 2, 7, 64])}] = {{ {r.randint(1, 1000)} }};", f"u lw{i} = {r.randint(1, 1000)};"]
        if protected:
            s.append(f'__attribute__((visibility("protected"))) u lp{i} = {r.randint(1, 99)};')
            s.append(f'__attribute__((visibility("protected"))) u pf{i}(u x) {{ return x * {r.randint(2, 9)} + lp{i}; }}')
        s.append(f'__attribute__((visibility("hidden"))) u hid{i}(u x) {{ return x ^ {r.randint(1, 999)}; }}')
        s.append(f"__attribute__((weak)) u common_fn(u x) {{ return x + {100 + i}; }}" if r.random() < 0.5
                 else f"u common_fn{i}(u x) {{ return x + {200 + i}; }}")
        s.append(f"u common_var = {300 + i};" if r.random() < 0.3 else f"u common_var{i} = {i};")
        if tls:
            s.append(f"__thread u tl{i} = {r.randint(1, 50)}; __thread u tz{i};")
        if ifunc:
            s.append(f"static u impl_a{i}(u x) {{ return x + 1; }} static u impl_b{i}(u x) {{ return x + 2; }}")
            s.append(f"static void *res{i}(void) {{ return {r.choice(['impl_a', 'impl_b'])}{i}; }}")
            s.append(f'u ifn{i}(u) __attribute__((ifunc("res{i}")));')
        if versioned:
            s.append(f"u vf{i}_old(u x) {{ return x + 11; }} u vf{i}_new(u x) {{ return x + 22; }}")
            s.append(f'__asm__(".symver vf{i}_old,vf{i}@V1"); __asm__(".symver vf{i}_new,vf{i}@@V2");')
            files[f"l{i}.map"] = f"V1 {{ global: *; }};\nV2 {{ global: vf{i}; }} V1;\n"
        for j in deps:
            s.append(f"extern u lv{j}[]; extern u lw{j}; u lf{j}(u);")
            s.append(f"u *ptr{i}_{j} = &lw{j}; u (*fp{i}_{j})(u) = lf{j};")
            if tls:
                s.append(f"extern __thread u tl{j};")
        s.append("u common_fn(u) __attribute__((weak)); extern u common_var __attribute__((weak));")
        s.append("extern u exe_var __attribute__((weak)); u exe_fn(u) __attribute__((weak));")
        s.append("extern u missing_var __attribute__((weak)); u missing_fn(u) __attribute__((weak));")
        body = [f"  u a = x + lv{i}[0] + lw{i} + hid{i}(x);"]
        if protected:
            body.append(f"  a += pf{i}(a & 7) + lp{i};")
        if tls:
            body.append(f"  tl{i} += a & 3; tz{i} += 1; a += tl{i} + tz{i};")
        if ifunc:
            body.append(f"  a += ifn{i}(a & 15);")
        if versioned:
            body.append(f"  a += vf{i}_new(1);")
        for j in deps:
            body.append(f"  a += lf{j}(a & 255) + *ptr{i}_{j} + fp{i}_{j}(3) + lv{j}[0];")
            if tls:
                body.append(f"  a += tl{j};")
            body.append(f"  a += (fp{i}_{j} == lf{j}) * 1000;")
        body += ["  if (&common_fn) a += common_fn(a & 31); if (&common_var) a += common_var;",
                 "  if (&exe_var) a += exe_var; if (&exe_fn) a += exe_fn(5);",
                 "  a += (&missing_var != 0) * 7 + (missing_fn != 0) * 13;", "  return a;"]
        s.append(f"u lf{i}(u x) {{\n" + "\n".join(body) + "\n}")
        s.append(f"void *addr_lf{i}(void) {{ return (void *)lf{i}; }} void *addr_lw{i}(void) {{ return (void *)&lw{i}; }}")
        # Local-dynamic and local-exec are only valid for a module's own TLS; other modules' needs GD or IE.
        model = r.choice(["", "-ftls-model=global-dynamic", "-ftls-model=initial-exec"])
        units.append(Unit(f"l{i}", "\n".join(s) + "\n", [opt, "-fPIC", *sections] + ([model] if model else [])))
        libs.append((versioned, ifunc))
        flags = [f"-Wl,--version-script=l{i}.map"] if versioned else []
        if r.random() < 0.15:
            flags.append("-Wl,-Bsymbolic")
        modules.append(Module(f"l{i}", [f"l{i}"], shared=True, ldflags=flags, deps=[f"l{j}" for j in deps]))
    pie = r.random() < 0.6
    s = ["#include <stdio.h>", "#include <stdint.h>", "typedef unsigned long u;"]
    for i, (versioned, ifunc) in enumerate(libs):
        s.append(f"extern u lv{i}[]; extern u lw{i}; u lf{i}(u); void *addr_lf{i}(void); void *addr_lw{i}(void);")
        if tls:
            s.append(f"extern __thread u tl{i};")
        if versioned:
            s.append(f"u vf{i}(u);")
        if ifunc:
            s.append(f"u ifn{i}(u);")
    if r.random() < 0.5:
        s.append("u common_fn(u x) { return x * 3; }")
    if r.random() < 0.3:
        s.append("u common_var = 4242;")
    if r.random() < 0.5:
        s.append("u exe_var = 77; u exe_fn(u x) { return x + 88; }")
    exe_tls = tls and r.random() < 0.5
    if exe_tls:
        s.append(f"__thread u etl = {r.randint(1, 9)}; __thread u etz;")
    s.append("u *dptr[] = { " + ", ".join(f"&lw{i}, lv{i}" for i in range(nlib)) + " };")
    s.append("u (*dfp[])(u) = { " + ", ".join(f"lf{i}" for i in range(nlib)) + " };")
    m = ["int main(void) {", "  u s = 1;"]
    for i, (versioned, ifunc) in enumerate(libs):
        m += [f"  s = s * 31 + lf{i}(s & 1023);", f"  s = s * 31 + lw{i} + lv{i}[0];",
              f"  s = s * 31 + (addr_lf{i}() == (void *)lf{i}) + 2 * (addr_lw{i}() == (void *)&lw{i});",
              f"  s = s * 31 + (dptr[{2 * i}] == &lw{i}) + 2 * (dfp[{i}] == lf{i}) + *dptr[{2 * i + 1}];",
              f"  lw{i} += 5; s = s * 31 + lf{i}(1);"]
        if tls:
            m.append(f"  tl{i} += 3; s = s * 31 + tl{i};")
        if versioned:
            m.append(f"  s = s * 31 + vf{i}(1);")
        if ifunc:
            m.append(f"  s = s * 31 + ifn{i}(2) + 5 * (ifn{i} != 0);")
    if exe_tls:
        m.append("  etl += etz + 1; s = s * 31 + etl;")
    m.append('  printf("%lu\\n", s);\n  return 0;\n}')
    s.append("\n".join(m))
    exe_model = r.choice(["", "-ftls-model=initial-exec"])
    units.append(Unit("m", "\n".join(s) + "\n", [opt, "-fPIE" if pie else "-fno-pic", *sections]
                      + ([exe_model] if exe_model else [])))
    common = [f"-Wl,--hash-style={r.choice(['gnu', 'sysv', 'both'])}"]
    if r.random() < 0.4:
        common.append("-Wl,-z,now")
    if r.random() < 0.2:
        common.append("-Wl,-z,norelro")
    if gc:
        common.append("-Wl,--gc-sections")
    for module in modules:
        module.ldflags += common
    exe_flags = ["-pie" if pie else "-no-pie", *common] + (["-Wl,--as-needed"] if r.random() < 0.3 else [])
    modules.append(Module("exe", ["m"], ldflags=exe_flags, deps=[f"l{i}" for i in range(nlib)]))
    return Program(units, modules, files)


# --------------------------------------------------------------------------- family: tls

TLS_MODELS = ("", "-ftls-model=global-dynamic", "-ftls-model=local-dynamic", "-ftls-model=initial-exec",
              "-ftls-model=local-exec")


def gen_tls(r: random.Random, t: Target) -> Program:
    n = r.randint(2, 4)
    tvars, files = [], []  # tvars: (file, name, length, alignment, static)
    for k in range(n):
        s, mine = ["#include <stdint.h>", "typedef unsigned long u;"], []
        for j in range(r.randint(1, 4)):
            length = r.choice([1, 1, 2, 3, 5, 17, 64])
            align = r.choice([0, 1, 4, 8, 16, 32, 64, 128, 256])
            static = r.random() < 0.3
            init = r.choice(["", " = {0}", " = {%d, %d}" % (r.randint(1, 999), r.randint(1, 999)), " = {%d}" % r.randint(1, 999)])
            if length == 1 and "," in init:
                init = " = {%d}" % r.randint(1, 999)
            attr = f" __attribute__((aligned({align})))" if align else ""
            s.append(f"{'static ' if static else ''}__thread u tv{k}_{j}[{length}]{attr}{init};")
            mine.append((k, f"tv{k}_{j}", length, align or 8, static))
        tvars += mine
        files.append((s, mine))
    ifuncs = []
    for k, (s, mine) in enumerate(files):
        ext = [v for v in tvars if v[0] != k and not v[4] and r.random() < 0.5]
        s += [f"extern __thread u {v[1]}[];" for v in ext]
        body = ["  u h = x;"]
        for _, name, length, align, _ in mine + ext:
            idx = r.randrange(length)
            body.append(f"  {name}[{idx}] += x + {r.randint(1, 9)}; h = h * 31 + {name}[{idx}];")
            body.append(f"  h = h * 3 + ((uintptr_t){name} % {align} != 0) * 100000;")
        s.append(f"u touch{k}(u x) {{\n" + "\n".join(body) + "\n  return h;\n}")
        if r.random() < 0.5:
            s.append(f"static u impa{k}(u x) {{ return x * {r.randint(2, 9)}; }}\n"
                     f"static u impb{k}(u x) {{ return x + {r.randint(1, 99)}; }}")
            s.append(f"static u (*res{k}(void))(u) {{ return {r.choice(['impa', 'impb'])}{k}; }}")
            s.append(f'u ifn{k}(u) __attribute__((ifunc("res{k}")));\nu (*ifp{k})(u) = ifn{k};')
            ifuncs.append(k)
    m = ["#include <stdio.h>\n#include <stdint.h>\n#include <pthread.h>\ntypedef unsigned long u;"]
    m += [f"u touch{k}(u);" for k in range(n)] + [f"u ifn{k}(u); extern u (*ifp{k})(u);" for k in ifuncs]
    m.append("static u all(u seed) {\n  u h = seed;\n" + "".join(f"  h = h * 7 + touch{k}(h % 1000);\n" for k in range(n))
             + "  return h;\n}")
    m.append("static void *thr(void *a) { u s = (u)(uintptr_t)a; u r1 = all(s); u r2 = all(r1 % 97); "
             "return (void *)(uintptr_t)(r2 ^ r1); }")
    m.append("int main(void) {\n  pthread_t t[2]; void *ret[2];\n"
             "  for (int i = 0; i < 2; i++) pthread_create(&t[i], 0, thr, (void *)(uintptr_t)(i + 5));\n"
             "  u mine = all(3); mine = all(mine % 13);\n"
             "  for (int i = 0; i < 2; i++) pthread_join(t[i], &ret[i]);\n"
             '  printf("%lx %lx %lx\\n", mine, (u)(uintptr_t)ret[0], (u)(uintptr_t)ret[1]);')
    m += [f'  printf("if{k} %d %lu %lu\\n", ifp{k} == ifn{k}, ifn{k}(7), ifp{k}(9));' for k in ifuncs]
    m.append("  return 0;\n}")
    mode = r.choice(EXEC_MODES + ("shared",))
    opt = r.choice(["-O0", "-O2"])
    gc = r.random() < 0.3
    units = []
    for k, source in enumerate([f[0] for f in files] + [m]):
        model = r.choice(TLS_MODELS)
        if mode == "shared":  # variables may live in the other module: only GD and IE reach them
            model = {"-ftls-model=local-dynamic": "-ftls-model=global-dynamic",
                     "-ftls-model=local-exec": "-ftls-model=initial-exec"}.get(model, model)
        cflags = [opt, pic_flag(mode)] + [f for f in (model, r.choice(t.tls_dialects)) if f]
        units.append(Unit(f"f{k}", "\n".join(source) + "\n", cflags + (["-ffunction-sections", "-fdata-sections"] if gc else [])))
    modules = split_shared(r, [u.name for u in units], mode, ["-pthread"] + (["-Wl,--gc-sections"] if gc else []))
    if r.random() < 0.3 and len(modules[0].units) > 1:
        modules[0].partial = r.randint(1, len(modules[0].units))
    return Program(units, modules)


# --------------------------------------------------------------------------- family: init

WORDS = ("alpha", "beta", "gamma", "delta", "hello world", "world", "lo world", "a", "", "xyzzy", "gamma ray", "ray")
NOTE = ("#include <unistd.h>\n#include <string.h>\ntypedef unsigned long u;\n"
        'static void note(const char *s) { write(1, s, strlen(s)); write(1, " ", 1); }')


def gen_init(r: random.Random, t: Target) -> Program:
    n = r.randint(2, 5)
    files = []
    for k in range(n):
        s, strs, cst = [NOTE], [], False
        for j in range(r.randint(0, 4)):
            kind = r.choice(["ctor", "ctor", "dtor", "ctors", "dtors", "init", "fini"])
            body = f'static void e{k}_{j}(void) {{ note("{kind[0]}{k}.{j}"); }}'
            if kind in ("ctor", "dtor"):
                priority = f"({r.randint(101, 65535)})" if r.random() < 0.5 else ""
                s.append(f"__attribute__(({'constructor' if kind == 'ctor' else 'destructor'}{priority})) " + body)
            else:
                section = {"ctors": ".ctors", "dtors": ".dtors", "init": ".init_array", "fini": ".fini_array"}[kind]
                if r.random() < 0.4:
                    section += f".{r.randint(100, 65535):05d}"
                s += [body, f'__attribute__((used, section("{section}"))) static void (*p_e{k}_{j})(void) = e{k}_{j};']
        for j in range(r.randint(1, 5)):
            word = r.choice(WORDS)
            s.append(f'const char *str{k}_{j} = "{word}" + {r.randint(0, len(word))};')
            strs.append(f"str{k}_{j}")
        if r.random() < 0.6:
            values = ", ".join(str(r.randint(0, 9999)) for _ in range(4))
            s.append(f"const unsigned *cst{k} = (const unsigned[]){{{values}}} + {r.randint(0, 3)};")
            cst = True
        s.append(f"u arr{k}[8] = {{{', '.join(str(r.randint(0, 999)) for _ in range(8))}}};")
        s.append(f"u fn{k}(u x) {{ return x * {r.randint(2, 9)} + arr{k}[{r.randint(0, 7)}]; }}")
        files.append((s, strs, cst))
    for k, (s, _, _) in enumerate(files):
        o = r.randrange(n)
        s += [f"extern u arr{o}[]; u fn{o}(u);", f"u *ptr{k} = &arr{o}[{r.randint(0, 7)}];",
              f"u (*const tab{k}[2])(u) = {{fn{o}, fn{k}}};",
              f"extern const char *{files[o][1][0]}; const char *const *sp{k} = &{files[o][1][0]};"]
    m = [NOTE, "#include <stdio.h>"]
    for k, (_, strs, cst) in enumerate(files):
        m.append(f"extern u *ptr{k}; extern u (*const tab{k}[2])(u); extern const char *const *sp{k};")
        m += [f"extern const char *{name};" for name in strs] + ([f"extern const unsigned *cst{k};"] if cst else [])
    if r.random() < 0.5:
        m += ['static void pre0(void) { note("P0"); }',
              '__attribute__((used, section(".preinit_array"))) static void (*pp0)(void) = pre0;']
    m.append('int main(void) {\n  char b[64]; note("MAIN");')
    for k, (_, strs, cst) in enumerate(files):
        m.append(f'  snprintf(b, sizeof b, "p%lu/%lu/%lu", *ptr{k}, tab{k}[0](3), tab{k}[1](5)); note(b);')
        m.append(f'  snprintf(b, sizeof b, "<%s>", *sp{k}); note(b);')
        m += [f'  snprintf(b, sizeof b, "[%s]", {name}); note(b);' for name in strs]
        if cst:
            m.append(f'  snprintf(b, sizeof b, "c%u", *cst{k}); note(b);')
    m.append('  note("END");\n  return 0;\n}')
    mode = r.choice(EXEC_MODES + ("shared",))
    cflags = [r.choice(["-O0", "-O2"]), pic_flag(mode)]
    if r.random() < 0.4:
        cflags += ["-ffunction-sections", "-fdata-sections"]
    units = [Unit(f"f{k}", "\n".join(source) + "\n", cflags) for k, source in enumerate([f[0] for f in files] + [m])]
    ldflags = (["-Wl,--gc-sections"] if r.random() < 0.3 else []) + (["-Wl,-z,norelro"] if r.random() < 0.2 else [])
    return Program(units, split_shared(r, [u.name for u in units], mode, ldflags))


# --------------------------------------------------------------------------- family: relax

# Padding that leaves a call near the reach of c.j/c.jal (2 KiB) or jal (1 MiB), or
# data near the edge of the window gp reaches (4 KiB around .sdata + 0x800).
CODE_GAPS = (0, 2, 4, 6, 30, 2030, 2040, 2044, 2046, 2048, 2050, 4080, 4094, 4096, 4098)
FAR_GAPS = (524288, 1048500, 1048550, 1048560, 1048570, 1048574, 1048576, 1048578, 1048590, 1048700)
DATA_GAPS = (0, 1, 2, 8, 100, 1000, 2000, 2030, 2040, 2047, 2048, 2056, 4090, 4096, 4100, 60000)
TLS_GAPS = (0, 8, 2000, 2036, 2040, 2044, 2048, 2052, 4096)
ABSOLUTES = (0, 1, 16, 2044, 2047, 2048, 2049, 4095, 4096, 0x1F7FF, 0x1F800, 0x1FFFF, 0x20000, 0x7FFF0000,
             0x7FFFF000, -1, -2048, -2049)

# Points gp at its symbol and tp at the TLS initialization image, which PT_TLS locates
# (no thread is ever started, so the image itself serves as the block).
RELAX_START = """\
 .section .text.start,"ax",@progbits
 .globl _start, fail
_start:
 .option push
 .option norelax
 lla gp, __global_pointer$
 .option pop
{tls} call {checks}
 li a0, 0
fail:
 li a7, 93
 ecall
"""
RELAX_TLS = """\
 lui a0, %tprel_hi(tv0)
 lla a0, __ehdr_start
 {load} a1, {phoff}(a0)
 add a0, a0, a1
1: lw a1, 0(a0)
 li a2, 7
 beq a1, a2, 2f
 addi a0, a0, {phentsize}
 j 1b
2: {load} tp, {vaddr}(a0)
"""
RELAX_SCRIPT = """\
ENTRY(_start)
SECTIONS {{
  . = {base:#x} + SIZEOF_HEADERS;
  .note : {{ *(.note.*) }}
  .text : SUBALIGN({subalign}) {{ *(.text.start) *(.text .text.*) }}
  . = ALIGN(0x1000);
  .rodata : {{ *(.srodata .srodata.*) *(.rodata .rodata.*) }}
  . = ALIGN(0x1000);
  .tdata : {{ *(.tdata .tdata.*) }}
  .got : {{ *(.got.plt) *(.got) }}
  .sdata : {{ __global_pointer$ = . + 0x800; *(.sdata .sdata.*) }}
  .data : {{ *(.data .data.*) }}
  .sbss : {{ *(.sbss .sbss.*) }}
  .bss : {{ *(.bss .bss.*) }}
}}
"""


def gen_relax(r: random.Random, t: Target) -> Program:
    word, store = ("ld", "sd") if t.bits == 64 else ("lw", "sw")
    n = r.randint(1, 4)
    compressed = [r.random() < 0.8 for _ in range(n)]
    text: list[list[str]] = [[] for _ in range(n)]
    data: list[list[str]] = [[] for _ in range(n)]

    def gap(unit: int, size: int) -> str:
        return f" .space {size if compressed[unit] else (size + 3) & ~3}\n" if size else ""

    # Functions return a0 + VALUE, plus their own misalignment.
    functions = []
    far = 5
    for i in range(r.randint(4, 14)):
        unit, power = r.randrange(n), r.choice((1, 1, 2, 3, 4, 6))
        size = r.choice(CODE_GAPS + FAR_GAPS) if far else r.choice(CODE_GAPS)
        far -= size in FAR_GAPS
        value = r.randint(1, 2000)
        before, after = r.random() < 0.6, r.random() < 0.4
        power = power if compressed[unit] else max(power, 2)
        text[unit].append(
            f' .section .text.{r.choice((f"f{i}", "x"))},"ax",@progbits\n{gap(unit, size) if before else ""}'
            f" .p2align {power}\n .globl fn{i}\n .type fn{i}, @function\nfn{i}:\n auipc t0, 0\n"
            f" andi t0, t0, {(1 << power) - 1}\n add a0, a0, t0\n addi a0, a0, {value}\n ret\n"
            f'{gap(unit, size) if after else ""}')
        functions.append(value)

    variables = []  # (value of the first word, of the second, writable)
    for i in range(r.randint(3, 10)):
        section, flags = r.choice(((".sdata", '"aw"'), (".data", '"aw"'), (".sbss", '"aw", @nobits'),
                                   (".srodata", '"a"'), (".rodata", '"a"')))
        value = 0 if section == ".sbss" else r.randint(1, 2**31 - 1)
        second = 0 if section == ".sbss" else i + 1
        body = " .space 8" if section == ".sbss" else f" .word {value}, {second}"
        data[r.randrange(n)].append(
            f" .section {section}, {flags}\n .space {r.choice(DATA_GAPS)}\n .p2align {r.choice((2, 3, 4, 6))}\n"
            f" .globl dv{i}\ndv{i}:\n{body}\n")
        variables.append((value, second, "ro" not in section))
    threads = []
    for i in range(r.randint(0, 4)):
        value = r.randint(1, 2**30)
        data[r.randrange(n)].append(
            f' .section .tdata, "awT", @progbits\n .space {r.choice(TLS_GAPS)}\n .p2align {r.choice((2, 3, 4))}\n'
            f" .globl tv{i}\ntv{i}: .word {value}\n")
        threads.append(value)
    absolutes = [r.choice(ABSOLUTES) for _ in range(r.randint(0, 4))]

    number = 0

    def expect(value: int) -> str:
        """Leave through `fail` with the check's number unless a0 holds VALUE."""
        nonlocal number
        number = number % 255 + 1
        return (f" li a1, {value}\n beq a0, a1, 9f\n li a0, {number}\n lui t1, %hi(fail)\n jr %lo(fail)(t1)\n9:\n")

    def check() -> str:
        kind = r.choices(("call", "data", "tls", "absolute", "align"), (50, 30, 10, 10, 15))[0]
        if kind == "call":
            i = r.randrange(len(functions))
            how = r.choice(("call", "call", "call", "call", "plt", "la", "lla", "tail", "branch"))
            jump = {"call": f" call fn{i}\n", "plt": f" call fn{i}@plt\n", "la": f" la t1, fn{i}\n jalr t1\n",
                    "lla": f" lla t1, fn{i}\n jalr t1\n", "tail": f" lla ra, 8f\n tail fn{i}\n8:\n",
                    "branch": f" beqz zero, 7f\n ebreak\n7: call fn{i}\n"}[how]
            return " li a0, 7\n" + jump + expect(functions[i] + 7)
        if kind == "data":
            i = r.randrange(len(variables))
            value, second, writable = variables[i]
            how = r.choice(("lla", "la", "abs", "abs-low", "pcrel", "addend", "store"))
            if how == "store" and writable:
                new = r.randint(1, 9999)
                return (f" lw a2, dv{i}\n li a3, {new}\n sw a3, dv{i}, t0\n lui a5, %hi(dv{i})\n"
                        f" lw a0, %lo(dv{i})(a5)\n sw a2, %lo(dv{i})(a5)\n" + expect(new)
                        + f" lw a0, dv{i}\n" + expect(value))
            return {"lla": f" lla a0, dv{i}\n lw a0, 0(a0)\n", "la": f" la a0, dv{i}\n lw a0, 0(a0)\n",
                    "abs-low": f" lui a0, %hi(dv{i})\n lw a0, %lo(dv{i})(a0)\n", "pcrel": f" lw a0, dv{i}\n",
                    "addend": f" lui a0, %hi(dv{i}+4)\n lw a0, %lo(dv{i}+4)(a0)\n",
                    }.get(how, f" lui a0, %hi(dv{i})\n addi a0, a0, %lo(dv{i})\n lw a0, 0(a0)\n"
                    ) + expect(second if how == "addend" else value)
        if kind == "tls" and threads:
            i = r.randrange(len(threads))
            high = f" lui a0, %tprel_hi(tv{i})\n add a0, a0, tp, %tprel_add(tv{i})\n"
            return r.choice((high + f" addi a0, a0, %tprel_lo(tv{i})\n lw a0, 0(a0)\n",
                             high + f" lw a0, %tprel_lo(tv{i})(a0)\n",
                             f" la.tls.ie a0, tv{i}\n add a0, a0, tp\n lw a0, 0(a0)\n")) + expect(threads[i])
        if kind == "absolute" and absolutes:
            i = r.randrange(len(absolutes))
            return f" lui a0, %hi(ab{i})\n addi a0, a0, %lo(ab{i})\n" + expect(absolutes[i])
        align = r.choice((8, 16, 32, 64))
        return f" .balign {align}\n auipc a0, 0\n andi a0, a0, {align - 1}\n" + expect(0)

    for unit in range(n):
        body = "".join(check() for _ in range(r.randint(3, 12)))
        onward = f" call check{unit + 1}\n" if unit + 1 < n else ""
        text[unit].insert(r.randint(0, len(text[unit])),
                          f' .section .text.c{unit},"ax",@progbits\n .globl check{unit}\n'
                          f" .balign {r.choice((2, 4, 16)) if compressed[unit] else 4}\ncheck{unit}:\n"
                          f" addi sp, sp, -16\n {store} ra, 8(sp)\n{body}{onward} {word} ra, 8(sp)\n"
                          f" addi sp, sp, 16\n ret\n"
                          + (gap(unit, r.choice(CODE_GAPS)) if r.random() < 0.5 else ""))
    offsets = dict(phoff=32, phentsize=56, vaddr=16) if t.bits == 64 else dict(phoff=28, phentsize=32, vaddr=8)
    start = RELAX_START.format(tls=RELAX_TLS.format(load=word, **offsets) if threads else "", checks="check0")
    units = [Unit(f"u{k}", (start if k == 0 else "") + "".join(text[k] + data[k]),
                  [f"-march=rv{t.bits}{'gc' if compressed[k] else 'g'}", f"-mabi={'lp64d' if t.bits == 64 else 'ilp32d'}"],
                  "s") for k in range(n)]

    exe = Module("exe", [u.name for u in units])
    exe.ldflags = ["-static", "-nostdlib", f"-march=rv{t.bits}gc", units[0].cflags[1]]
    exe.ldflags += [f"-Wl,--defsym=ab{i}={value & (2**t.bits - 1):#x}" for i, value in enumerate(absolutes)]
    exe.layout = [f"-Wl,{flag}" for flag in ("--no-relax", "--gc-sections", "--emit-relocs", "-z,separate-code",
                                              "--sort-section=alignment") if r.random() < 0.2]
    exe.lld_layout = [f"-Wl,{flag}" for flag, odds in (("--relax-gp", 0.7), ("--icf=all", 0.2)) if r.random() < odds]
    exe.partial = n if r.random() < 0.4 else 0
    program = Program(units, [exe], checked=True)
    if r.random() < 0.4:
        program.files["script.ld"] = RELAX_SCRIPT.format(base=r.choice((0x10000, 0x11000, 0x1E000, 0x400000)),
                                                         subalign=r.choice((4, 8, 16, 32, 64, 256)))
        exe.layout.append("-Wl,-T,script.ld")
    return program


FAMILIES = {"thunks": gen_thunks, "dynamic": gen_dynamic, "tls": gen_tls, "init": gen_init, "relax": gen_relax}


def generate(family: str, target: Target, seed: int) -> Program:
    return FAMILIES[family](random.Random(f"{family}/{target.name}/{seed}"), target)


# --------------------------------------------------------------------------- linking and running

# Linker name -> (gcc -fuse-ld flavor, whose behaviour it takes)
LINKERS = {"gnu": "bfd", "bald-bfd": "bfd", "lld": "lld", "bald-lld": "lld"}


def stage(work: Path, target: Target, bald: Path, gnu: str, lld: str) -> Path:
    """WORK/.linkers/TARGET/NAME/ld.FLAVOR, for gcc -B."""
    root = work / ".linkers" / target.name
    for name, flavor in LINKERS.items():
        path = root / name / f"ld.{flavor}"
        path.parent.mkdir(parents=True, exist_ok=True)
        real = {"gnu": gnu, "lld": lld}.get(name, str(bald))
        if path.is_symlink() and os.readlink(path) != real:
            path.unlink()
        if not path.is_symlink():
            path.symlink_to(real)
    return root


class Session:
    """Builds and runs one program in DIR, logging every command to commands.sh."""

    def __init__(self, d: Path, target: Target, linkers: Path):
        self.d, self.target, self.linkers = d, target, linkers
        self.log = open(d / "commands.sh", "w")
        self.log.write(f"cd {shlex.quote(str(d))}\n")

    def sh(self, args: list[str], timeout: int = 300, env: dict | None = None) -> subprocess.CompletedProcess:
        self.log.write(shlex.join(args) + "\n")
        self.log.flush()
        return subprocess.run(args, cwd=self.d, capture_output=True, text=True, timeout=timeout, env=env)

    def compile(self, program: Program) -> str | None:
        for name, text in program.files.items():
            (self.d / name).write_text(text)
        for unit in program.units:
            (self.d / unit.file).write_text(unit.source)
            p = self.sh([self.target.cc, "-c", unit.file, "-o", f"{unit.name}.o", *unit.cflags])
            if p.returncode:
                return p.stderr
        return None

    def link_and_run(self, program: Program, linker: str, out: str, layout: bool = True) -> str:
        flavor = LINKERS[linker]
        (self.d / out).mkdir(exist_ok=True)
        driver = [self.target.cc, f"-fuse-ld={flavor}", f"-B{self.linkers / linker}/"]
        for module in program.modules:
            inputs = [f"{u}.o" for u in module.units]
            if module.partial and layout:
                partial = f"{out}/{module.name}-r.o"
                p = self.sh([str(self.linkers / linker / f"ld.{flavor}"), "-r", "-o", partial, *inputs[:module.partial]])
                if p.returncode:
                    return "LINKFAIL -r: " + p.stderr.strip()[:300]
                inputs = [partial] + inputs[module.partial:]
            args = driver + ["-o", f"{out}/{module.output}", *inputs, *module.ldflags]
            if module.shared:
                args += ["-shared", f"-Wl,-soname,{module.output}"]
            if layout:
                args += module.layout + (module.lld_layout if flavor == "lld" else [])
            args += [f"-L{out}"] + [f"-l{dep}" for dep in module.deps]
            p = self.sh(args)
            if p.returncode:
                return f"LINKFAIL {module.name}: " + p.stderr.strip()[:300]
        env = dict(os.environ, LD_LIBRARY_PATH=str(self.d / out))
        try:
            p = self.sh(qemu(self.target) + [f"{out}/a.out"], timeout=30, env=env)
        except subprocess.TimeoutExpired:
            return "TIMEOUT"
        return f"rc={p.returncode} {p.stdout.strip()} {p.stderr.strip()[:200]}"


def succeeded(result: str | None) -> bool:
    return bool(result) and result.startswith("rc=0 ")


def judge(results: dict[str, str], lld_target: bool, checked: bool = False) -> tuple[str, str]:
    """The verdict for one program from each linker's result (`oracle` when the family has one).

    A CHECKED program verifies itself, so its oracle alone says that it is valid."""
    expected = results.get("oracle", results["gnu"])
    if not succeeded(expected) and "oracle" in results:
        return "skip", "the oracle program failed"
    if checked:
        results = {**results, "gnu": expected}
    if not succeeded(results["gnu"]):
        return "skip", "GNU ld refused the link" if results["gnu"].startswith("LINKFAIL") else "GNU ld's program failed"
    if results["gnu"] != expected:
        return "skip", "GNU ld's program differs from the oracle"
    failures = []
    if results["bald-bfd"] != expected:
        failures.append(f"bald as ld.bfd printed {results['bald-bfd'][:300]!r}, GNU ld {expected[:300]!r}")
    if lld_target:
        accepted = {expected} | ({results["lld"]} if succeeded(results.get("lld")) else set())
        # Refusing a link that LLD refuses too (a branch out of x86-64's +-2 GiB, say) is LLD's behaviour.
        refused = results["bald-lld"].startswith("LINKFAIL") and results.get("lld", "").startswith("LINKFAIL")
        if results["bald-lld"] not in accepted and not refused:
            failures.append(f"bald as ld.lld printed {results['bald-lld'][:300]!r}, "
                            f"LLD {results.get('lld', '')[:300]!r}, GNU ld {expected[:300]!r}")
    if failures:
        return "fail", "\n".join(failures)
    if lld_target and results.get("lld") != expected:
        return "pass", "LLD and GNU ld disagree"
    return "pass", ""


@dataclass(frozen=True)
class Job:
    family: str
    target: str
    seed: int
    work: str
    linkers: str
    static_pie: bool
    keep: bool


def run_job(job: Job) -> tuple[str, str, int, str, str]:
    target = TARGETS[job.target]
    program = generate(job.family, target, job.seed)
    d = Path(job.work) / job.target / job.family / str(job.seed)
    shutil.rmtree(d, ignore_errors=True)
    d.mkdir(parents=True)
    key = (job.target, job.family, job.seed)
    if program.static_pie() and not job.static_pie:
        shutil.rmtree(d)
        return (*key, "skip", "no rcrt1.o for static-pie")
    session = Session(d, target, Path(job.linkers))
    try:
        error = session.compile(program)
        if error:
            return (*key, "skip", "the compiler failed")
        results = {}
        if program.checked or any(m.layout for m in program.modules):
            results["oracle"] = session.link_and_run(program, "gnu", "oracle", layout=False)
        for linker in ("gnu", "bald-bfd") + (("lld", "bald-lld") if target.lld else ()):
            results[linker] = session.link_and_run(program, linker, linker)
        verdict, detail = judge(results, target.lld, program.checked)
    finally:
        session.log.close()
    if verdict == "fail":
        (d / "REPRO.txt").write_text(
            f"seed {job.seed}, family {job.family}, target {job.target}\n"
            f"rerun: scripts/difftest-elf-runtime.py {job.work} --target {job.target} --family {job.family} "
            f"--seed {job.seed} --seeds 1\n\n{detail}\n\n"
            + "".join(f"{name}: {result}\n" for name, result in results.items()))
    elif not job.keep:
        shutil.rmtree(d)
    return (*key, verdict, detail)


# --------------------------------------------------------------------------- main


def selection(value: str, known) -> list[str]:
    names = list(known) if value == "all" else value.split(",")
    unknown = [n for n in names if n not in known]
    if unknown:
        raise SystemExit(f"unknown {', '.join(unknown)}; choose from {', '.join(known)}")
    return names


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("work", type=Path, nargs="?", help="scratch directory, kept; default a temporary one, "
                        "removed unless a seed fails")
    parser.add_argument("--target", default="all", help="comma-separated targets, or all")
    parser.add_argument("--family", default="all", help="comma-separated families, or all")
    parser.add_argument("--seeds", type=int, default=20, help="seeds per target and family")
    parser.add_argument("--seed", type=int, default=0, help="first seed")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    parser.add_argument("--bald", type=Path, default=ROOT / "target" / "release" / "bald")
    parser.add_argument("--gnu-prefix", type=Path, default=Path("/opt/bald-test"), help="where build-gnu-ld.sh installed")
    parser.add_argument("--keep", action="store_true", help="keep passing seeds' directories too")
    args = parser.parse_args()
    if not args.bald.is_file():
        raise SystemExit(f"{args.bald} is missing; build it or pass --bald")
    temporary = args.work is None
    args.work = Path(tempfile.mkdtemp(prefix="difftest-elf-runtime-")) if temporary else args.work.resolve()
    lld = str(reference_lld("ld.lld"))
    jobs = []
    for name in selection(args.target, TARGETS):
        target = TARGETS[name]
        if absent := missing(target, args.gnu_prefix):
            print(f"skipping: {name}: missing {', '.join(absent)}")
            continue
        gnu = gnu_ld(target, args.gnu_prefix)
        if not gnu.startswith(str(args.gnu_prefix)):
            print(f"{name}: GNU ld 2.44 not under {args.gnu_prefix}; using {gnu}")
        linkers = stage(args.work, target, args.bald.resolve(), gnu, lld)
        static_pie = has_static_pie(target)
        for family in selection(args.family, FAMILIES):
            if family not in target.families:
                continue
            for seed in range(args.seed, args.seed + args.seeds):
                jobs.append(Job(family, name, seed, str(args.work), str(linkers), static_pie, args.keep))
    if not jobs:
        nothing_checked("no selected target has its tools")
    counts: dict[tuple[str, str], dict[str, int]] = {}
    skips: dict[str, int] = {}
    failed = 0
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for target, family, seed, verdict, detail in pool.map(run_job, jobs):
            tally = counts.setdefault((target, family), {"pass": 0, "fail": 0, "skip": 0, "disagree": 0})
            tally[verdict] += 1
            tally["disagree"] += detail == "LLD and GNU ld disagree"
            if verdict == "skip":
                reason = f"{target}: {detail}"
                skips[reason] = skips.get(reason, 0) + 1
            if verdict == "fail":
                failed += 1
                print(f"FAIL {target} {family} seed {seed}: {args.work / target / family / str(seed)}\n{detail}",
                      flush=True)
    for (target, family), tally in sorted(counts.items()):
        print(f"{target:8} {family:8} pass {tally['pass']:4}  fail {tally['fail']:3}  skip {tally['skip']:3}"
              + (f"  (LLD and GNU ld disagree on {tally['disagree']})" if tally["disagree"] else ""))
    for reason, count in sorted(skips.items()):
        print(f"skipping: {reason}: {count} programs")
    # A single seed may well need what the host lacks; a sweep of a target
    # that mostly skips is a broken compiler or oracle.
    unchecked = 0
    for name in sorted({target for target, _ in counts}):
        tallies = [tally for (target, _), tally in counts.items() if target == name]
        skipped = sum(tally["skip"] for tally in tallies)
        total = skipped + sum(tally["pass"] + tally["fail"] for tally in tallies)
        if args.seeds >= 5 and 2 * skipped > total:
            unchecked += 1
            print(f"FAILED: {name}: {skipped} of {total} programs compared nothing")
    if temporary and not failed and not args.keep:
        shutil.rmtree(args.work)
    return 1 if failed or unchecked else 0


if __name__ == "__main__":
    sys.exit(main())
