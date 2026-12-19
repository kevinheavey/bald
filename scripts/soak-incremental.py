#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Differential soak for the incremental patch ladder (rounds 57-58).

Random edit cycles over several target types. After every relink through
the cache, the SAME inputs are linked from scratch (BALD_CACHE=0) and the
outputs byte-compared for byte-preserving routes. Re-placing patches retain
owned reserves: compare their structure, loader metadata and execution instead.
Null links must preserve the prior output bytes. Any mismatch preserves the
inputs as a repro. Verdicts show which fast paths actually fired.
"""
from concurrent.futures import ThreadPoolExecutor
import os, random, subprocess, sys, shutil, tempfile
from pathlib import Path
from incremental_elf_oracle import Mismatch, compare_execution, compare_images

BALD = os.environ.get(
    "BALD",
    os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "target/release/bald"),
)
ROOT = None

OPS = ["a += x * {k};", "a ^= {k};", "a -= x + {k};", "a |= {k};",
       "a &= 0xffff ^ {k};", "a += {k};", "a ^= x << ({k} % 5);"]


class SoakMismatch(RuntimeError):
    pass


def body(nops, rng=random):
    lines = [OPS[rng.randrange(len(OPS))].format(k=rng.randrange(1, 9999))
             for _ in range(nops)]
    return " ".join(lines)

def func(name, call=None, nops=6, rng=random):
    inner = body(nops, rng)
    callpart = f" a += {call}(a);" if call else ""
    return f"int {name}(int x) {{ int a = x + 3; {inner}{callpart} return a; }}\n"

def run(cmd, cwd, env=None):
    e = dict(os.environ)
    if env:
        e.update(env)
    return subprocess.run(cmd, cwd=cwd, env=e, capture_output=True, text=True, timeout=60)

def verdict(stderr):
    if "bald: replace-link" in stderr:
        return "replace"
    if "bald: null-link" in stderr:
        return "null"
    if "bald: patch-link" in stderr:
        return "patch"
    return "full"

class Target:
    """One linked artifact plus its regeneration rules."""
    oracle = "byte-preserving routes identical; re-place loader/execution equivalent"
    COMPILER = ["cc"]

    def __init__(self, name, cycles, seed=0):
        self.name, self.cycles = name, cycles
        self.rng = random.Random(seed)
        self.dir = os.path.join(ROOT, name)
        shutil.rmtree(self.dir, ignore_errors=True)
        os.makedirs(self.dir)
        self.tally = {"null": 0, "patch": 0, "replace": 0, "full": 0}
        self.replaced = False

    def cc(self, fname, src, flags=None):
        Path(self.dir, fname).write_text(src)
        if flags is None:
            flags = self.FLAGS
        r = run([*self.COMPILER, "-c", *flags, fname, *self.compile_output(fname)], self.dir)
        assert r.returncode == 0, r.stderr

    def compile_output(self, fname):
        return []

    def start_link(self, link_args, scratch_cmd):
        self.link_args, self.scratch_cmd = link_args, scratch_cmd
        r = run(link_args, self.dir)
        assert r.returncode == 0, r.stderr

    def cycle(self):
        for i in self.edits():
            self.nops[i] = max(2, self.nops[i] + self.rng.randrange(-2, 3))
            self.regen(i)
        self.relink()
        self.check_output()

    def mismatch(self, message):
        raise SoakMismatch(f"MISMATCH in {self.name} — repro preserved in {self.dir}\n{message}")

    def relink(self):
        previous = Path(self.dir, "out").read_bytes()
        result = run(self.link_args, self.dir)
        assert result.returncode == 0, result.stderr
        route = verdict(result.stderr)
        self.tally[route] += 1
        if route == "null" and Path(self.dir, "out").read_bytes() != previous:
            self.mismatch("null link changed output bytes")
        # An in-place patch can keep a preceding re-place's layout; a full
        # link restores the scratch-layout byte oracle.
        self.replaced = route == "replace" or route in ("null", "patch") and self.replaced

    def execution_args(self, output):
        return ["./" + output]

    def compare(self, *, byte_identity):
        result = run(self.scratch_cmd, self.dir, env={"BALD_CACHE": "0"})
        assert result.returncode == 0, result.stderr
        try:
            compare_images(Path(self.dir, "out"), Path(self.dir, "scratch.bin"),
                           byte_identity=byte_identity)
            actual = self.execution_args("out")
            expected = self.execution_args("scratch.bin")
            if actual is not None:
                compare_execution(run(actual, self.dir), run(expected, self.dir))
        except Mismatch as error:
            self.mismatch(str(error))

class DirectLink(Target):
    def link(self, inputs, flags=(), output_flags=()):
        command = [BALD, "--no-fork", "--incremental", *flags]
        self.start_link([*command, "--stats", *output_flags, "-o", "out", *inputs],
                        [*command, *output_flags, "-o", "scratch.bin", *inputs])

    def check_output(self):
        self.compare(byte_identity=not self.replaced)


class StaticExe(DirectLink):
    """bald-direct, no libc, default unwind tables ON (eh body-copy path)."""
    FLAGS = ["-O1", "-ffunction-sections", "-fno-pic"]
    MAIN = ('int f0(int); int f1(int); int f2(int);\n'
            'void _start(void) { int r = f0(1) ^ f1(2) ^ f2(3);\n'
            '__asm__ volatile("mov $60, %%eax; mov %0, %%edi; syscall"'
            ' :: "r"(r) : "eax", "edi"); }\n')

    MAIN_FILE = "main.c"
    MAIN_FLAGS = FLAGS
    LINK_FLAGS = ()

    def prep(self):
        # f0 leaf, f1 calls extern helper (non-leaf CFI), f2 leaf.
        self.nops = [6, 6, 6]
        self.cc("h.c", "int helper(int x) { return x + 1; }\n")
        for i in range(3):
            self.regen(i)
        self.cc(self.MAIN_FILE, self.MAIN, self.MAIN_FLAGS)
        self.link(["h.o", "f0.o", "f1.o", "f2.o", "main.o"], self.LINK_FLAGS)

    def source(self, i):
        call = "helper" if i == 1 else None
        return ("int helper(int);\n" if call else "") + func(f"f{i}", call, self.nops[i], self.rng)

    def regen(self, i):
        self.cc(f"f{i}.c", self.source(i))

    def edits(self):
        # A third of cycles edit TWO files at once — the multi-file patch
        # regime (each drifted file must independently pass its shape check,
        # and the combined plan must obey the selected patch's contract).
        return self.rng.sample(range(3), 2 if self.rng.random() < 0.34 else 1)


class Aarch64StaticExe(StaticExe):
    """Cross-linked AArch64 executable: leaf edits exercise resize, symtab,
    and eh_frame repair; the non-leaf function deliberately supplies full
    fallbacks when an instruction relocation moves. Execution needs qemu,
    while independent ELF checks and byte-preserving routes need no emulator."""
    MAIN = ('.globl _start\n_start:\n bl f0\n mov w19, w0\n bl f1\n eor w19, w19, w0\n'
            ' bl f2\n eor w0, w19, w0\n mov w8, #93\n svc #0\n')

    COMPILER = ["clang", "-target", "aarch64-linux-gnu"]
    MAIN_FILE = "main.s"
    MAIN_FLAGS = []

    def compile_output(self, fname):
        return ["-o", os.path.splitext(fname)[0] + ".o"]

    def execution_args(self, output):
        qemu = shutil.which("qemu-aarch64") or shutil.which("qemu-aarch64-static")
        return [qemu, "./" + output] if qemu else None

class SharedLib(DirectLink):
    """bald-direct -shared: exported symbols, dynsym st_size repair path."""
    FLAGS = ["-O1", "-ffunction-sections", "-fPIC"]

    def prep(self):
        self.nops = [6, 6]
        self.cc("h.c", "int helper(int x) { return x * 2 + 1; }\n")
        for i in range(2):
            self.regen(i)
        self.link(["h.o", "g0.o", "g1.o"], output_flags=["-shared"])

    def regen(self, i):
        call = "helper" if i == 0 else None
        self.cc(f"g{i}.c",
                ("int helper(int);\n" if call else "") + func(f"g{i}", call, self.nops[i], self.rng))

    def edits(self):
        return [self.rng.randrange(2)]

    def execution_args(self, output):
        # A separate process prevents dlopen from reusing an older handle after
        # the same on-disk library is edited in place.
        script = ("import ctypes,json,sys; lib=ctypes.CDLL(sys.argv[1]); "
                  "print(json.dumps([[getattr(lib,name)(x) for x in (-17,0,3,123)] "
                  "for name in ('helper','g0','g1')]))")
        return [sys.executable, "-c", script, str(Path(self.dir, output))]

class DriverLink(Target):
    oracle = "execution-equivalent"
    FLAGS = ["-O1", "-ffunction-sections"]

    def prep(self):
        os.makedirs(os.path.join(self.dir, "ld"))
        os.symlink(BALD, os.path.join(self.dir, "ld", "ld"))
        self.nops = [self.INITIAL_OPS]
        self.regen(0)
        self.cc(self.MAIN_FILE, self.MAIN)
        inputs = [self.OBJECT, "main.o", "-o"]
        self.start_link([*self.DRIVER, "-Wl,--incremental,--stats", *inputs, "out"],
                        [*self.DRIVER, "-Wl,--incremental", *inputs, "scratch.bin"])

    def edits(self):
        return [0]

    def check_output(self):
        self.check_exit()
        self.compare(byte_identity=False)


class DriverPie(DriverLink):
    """gcc-driver dynamic PIE: crt files, libc, un-exported globals."""
    DRIVER = ["gcc", "-B./ld"]
    OBJECT = "f0.o"
    MAIN_FILE = "main.c"
    MAIN = ('#include <stdio.h>\nint f0(int);\n'
            'int main() { printf("%d\\n", f0(7)); return 0; }\n')
    INITIAL_OPS = 6

    def check_exit(self):
        assert run(["./out"], self.dir).returncode == 0

    def regen(self, i):
        self.cc("f0.c", func("f0", None, self.nops[i], self.rng))


class CppThrow(DriverLink):
    """g++ static with exceptions: throw through edited middle frames."""
    COMPILER = ["g++"]
    DRIVER = ["g++", "-B./ld", "-static"]
    OBJECT = "t.o"
    MAIN_FILE = "main.cpp"
    MAIN = ('#include <cstdio>\nint pad(int);\n'
            'int main() { try { pad(4); } catch (int e)'
            ' { std::printf("caught %d\\n", e); return 42; } return 1; }\n')
    INITIAL_OPS = 5

    def check_exit(self):
        rr = run(["./out"], self.dir)
        assert rr.returncode == 42, f"exception not caught: {rr.returncode}"

    def regen(self, i):
        inner = body(self.nops[i], self.rng)
        self.cc("t.cpp",
                "int flag;\n"
                "int depth(int x) { if (x != flag) throw x; return x; }\n"
                f"int pad(int x) {{ int a = x * 3 + 1; {inner} return depth(a) + 2; }}\n")


class GcStaticExe(StaticExe):
    """StaticExe under --gc-sections: every file carries an UNUSED function
    for gc to drop, and the patch machinery must keep its verdicts sound
    when jobs are a subset of sections."""
    LINK_FLAGS = ["--gc-sections"]

    def source(self, i):
        return super().source(i) + func(f"unused{i}", None, 4, self.rng)  # gc fodder


class ArchiveExe(DirectLink):
    """One edited object lives inside an archive: member edits re-pack the
    .a, whose note-level invalidation must force sound full links (members
    carry no patch state)."""
    FLAGS = ["-O1", "-ffunction-sections", "-fno-pic"]
    MAIN = ('int f0(int); int g0(int);\n'
            'void _start(void) { int r = f0(1) ^ g0(2);\n'
            '__asm__ volatile("mov $60, %%eax; mov %0, %%edi; syscall"'
            ' :: "r"(r) : "eax", "edi"); }\n')

    def prep(self):
        self.nops = [6, 6]
        self.regen(0)
        self.regen(1)
        self.cc("main.c", self.MAIN)
        self.link(["f0.o", "libt.a", "main.o"])

    def regen(self, i):
        name = "f0" if i == 0 else "g0"
        self.cc(f"{name}.c", func(name, None, self.nops[i], self.rng))
        if i == 1:
            assert run(["ar", "rcs", "libt.a", "g0.o"], self.dir).returncode == 0

    def edits(self):
        return [0 if self.rng.random() < 0.5 else 1]


def elf_x86_64_host():
    """The ladder is x86-64 Linux ELF by construction — `_start` exits through
    a raw `syscall` with %eax/%edi, and the targets link against a Linux libc.

    Probed rather than assumed, and probed for the MACHINE and not just the
    format: on arm64 macOS the first target died inside prep() on `unknown
    register name 'eax'`, an assertion failure that aborted test-all.sh --full
    before the self-host and corpus stages. A crash is not a verdict; a host
    that cannot run the soak should say so and let the rest of the sweep run.
    """
    d = tempfile.mkdtemp(prefix="bald-soak-probe-")
    with open(os.path.join(d, "p.c"), "w") as f:
        f.write("int probe(void){ return 0; }\n")
    r = subprocess.run(["cc", "-c", "p.c", "-o", "p.o"], cwd=d, capture_output=True)
    if r.returncode != 0:
        print("skipping: no working cc")
        print("skipping: this is a loud skip, not a pass: the patch ladder was NOT soaked")
        return False
    hdr = open(os.path.join(d, "p.o"), "rb").read(20)
    # e_machine is a halfword at 18; EM_X86_64 is 62.
    if hdr[:4] != b"\x7fELF" or int.from_bytes(hdr[18:20], "little") != 62:
        print(f"skipping: cc does not emit x86-64 ELF on this host ({sys.platform})")
        print("skipping: this is a loud skip, not a pass: the patch ladder was NOT soaked")
        return False
    return True


def aarch64_clang():
    """Clang's integrated cross assembler is enough: the soak never runs the
    artifact, and bald plus the scratch bald invocation are the two paths
    being compared."""
    d = tempfile.mkdtemp(prefix="bald-soak-aarch64-probe-")
    with open(os.path.join(d, "p.c"), "w") as f:
        f.write("int probe(void){ return 0; }\n")
    r = subprocess.run(["clang", "-target", "aarch64-linux-gnu", "-c",
                        "p.c", "-o", "p.o"], cwd=d, capture_output=True)
    if r.returncode != 0:
        print("skipping aarch64 incremental soak: clang cross-target unavailable")
        return False
    hdr = open(os.path.join(d, "p.o"), "rb").read(20)
    if hdr[:4] != b"\x7fELF" or int.from_bytes(hdr[18:20], "little") != 183:
        print("skipping aarch64 incremental soak: clang did not emit AArch64 ELF")
        return False
    return True


def run_target(target):
    target.prep()
    for _ in range(target.cycles):
        target.cycle()
    return f"{target.name}: {target.cycles} cycles, verdicts {target.tally} — all {target.oracle}"


def main():
    global ROOT
    if not elf_x86_64_host():
        return 0
    ROOT = tempfile.mkdtemp(prefix="bald-soak-")
    master = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 58)
    targets = [
        StaticExe("staticexe", 150, master.randrange(1 << 32)),
        SharedLib("sharedlib", 100, master.randrange(1 << 32)),
        GcStaticExe("gcstatic", 80, master.randrange(1 << 32)),
        ArchiveExe("archive", 60, master.randrange(1 << 32)),
        DriverPie("driverpie", 60, master.randrange(1 << 32)),
        CppThrow("cppthrow", 25, master.randrange(1 << 32)),
    ]
    if aarch64_clang():
        cross = Aarch64StaticExe("aarch64-static", 120, master.randrange(1 << 32))
        targets.append(cross)
        if not (shutil.which("qemu-aarch64") or shutil.which("qemu-aarch64-static")):
            print("AArch64 execution unavailable: checking ELF structure/loader facts and byte-preserving routes")
            cross.oracle = "byte-preserving routes identical; re-place loader-equivalent (execution unavailable)"
    workers = min(4, os.cpu_count() or 4, len(targets))
    try:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            # Schedule heaviest targets first while printing in deterministic target order.
            futures = {t.name: pool.submit(run_target, t)
                       for t in sorted(targets, key=lambda x: -x.cycles)}
            for target in targets:
                print(futures[target.name].result())
    except SoakMismatch as err:
        print(err)
        return 1
    print("SOAK CLEAN")
    return 0


if __name__ == "__main__":
    sys.exit(main())
