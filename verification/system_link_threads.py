"""Follow thread-local accesses in files from several linkers beside the Lean linker's own.

Each program and library uses its own variables and those of a library, by every access model. The
Lean checker finds the code, GOT entry and call of each access in both files. It also follows the
loader's search through the libraries of each. The programs run natively as well.
"""

import argparse
import re
import subprocess
import tempfile
from contextlib import chdir
from pathlib import Path

from link_libc import INTERP
from link_reference_tools import require, run

# The loader needs an allocator, which only libc has.
LIBC = "/lib/x86_64-linux-gnu/libc.so.6"

# The constructor and the table of functions need relocations in two ways.
OWNER = """
OUT __thread int first = 30, second __attribute__((aligned(64)));
static __thread int count = 1, rest[4] = {1, 2, 3, 4};
extern int plain[];
static int hidden(int n) { return rest[n] + count++; }
int (*table[])(int) = {hidden};
int *where(void) { return &first; }
__attribute__((constructor)) static void before(void) { plain[1] = 2; }
int answer(void) { return first + second + table[0](1) + plain[1]; }
"""
PLAIN = "int plain[2] = {5, 1}; int number(void) { return plain[0]; }"
# Too little of the first library.
RIVAL = "__thread int first = 9;"
APP = """
OUT extern __thread int first, second;
extern int plain[], answer(void), number(void), *where(void);
__thread int own = 1, zero[2];
static __thread long local_ = 2;
int *mine(int n) { return &zero[n]; }
__attribute__((noinline)) static int all(void) {
    if (&first != where()) return 1;
    second = 1;                       /* 30 + 1 + 3 + 2 */
    *mine(1) += own;
    return answer() + number() + zero[1] + (int)local_ - 2 + first / 30 - 1 + (plain[0] != 5);
}
__attribute__((force_align_arg_pointer, noreturn)) void _start(void) {
    __asm__ volatile ("syscall" : : "a"(231), "D"(all()));
    __builtin_unreachable();
}
"""
MODELS = [[f"-ftls-model={m}", f"-mtls-dialect={d}", *plt] for m in ("global-dynamic", "local-dynamic", "initial-exec")
          for d in ("gnu", "gnu2") for plt in ([], ["-fno-plt"])]
SHARED = [m for m in MODELS if m[2:] == [] or m[0].endswith("global-dynamic")]


def compile_c(name, source, flags):
    path = name + ".o"
    run("gcc", "-O2", "-fno-stack-protector", "-fno-asynchronous-unwind-tables", *flags, "-x", "c", "-c", "-o", path, "-", source=source)
    return path


def build(tool, d, model, code, now, extra=()):
    """Link the libraries and a program. Returns the commands with their outputs and libraries."""
    d.mkdir()
    flags = ["-z", "now" if now else "lazy", "--hash-style=both", "-rpath", "$ORIGIN"]
    plain, owner, app = d/"plain.so", d/"owner.so", d/"app"
    kind = ["-pie"] if code == "pie" else ["-no-pie"]
    jobs = [([*flags, "-shared", "-soname", "plain.so", "plain.o"], plain, []),
            ([*flags, "-shared", "-soname", "owner.so", f"owner{model}.o", plain, "--as-needed", INTERP], owner, [plain]),
            ([*flags, *kind, "--dynamic-linker", INTERP, f"app-{code}{model}.o", *extra, owner, plain, LIBC, "--as-needed", INTERP], app, [owner, plain])]
    for args, out, _ in jobs:
        run(tool, "-o", out, *args)
    return jobs


def test(ref, tools):
    checker = ref.with_name("SystemLinkThreadMain")
    compile_c("plain", PLAIN, ["-fPIC"])
    compile_c("rival", RIVAL, ["-fPIC"])
    total = 0

    def follow(own, other, failure=None):
        (args, _, libs), (_, out, others) = own, other
        text = run(checker, out, *(f"--with={p}" for p in libs), *(f"--against={p}" for p in others), *args, failure=failure)
        if failure is not None:
            return
        rows = [tuple(map(int, r)) for r in re.findall(
            r"file: (\d+) of (\d+) thread-local accesses, (\d+) calls, (\d+) imports and (\d+) libraries", text)]
        require(len(rows) == 2 and all(r[0] == r[1] for r in rows) and rows[0][1] == rows[1][1] and rows[0][3:] == rows[1][3:], (out, text))
        nonlocal total
        total += rows[0][0]

    for n, model in enumerate(SHARED):
        # The local model cannot reach a variable of another module, or one that another can replace.
        model = [*model, '-DOUT=__attribute__((tls_model("initial-exec")))' if "local" in model[0] else "-DOUT="]
        compile_c(f"owner{n}", OWNER, ["-fPIC", *model])
        compile_c(f"app-pie{n}", APP, ["-fPIE", *(model if n % 2 else model[-1:])])
        compile_c(f"app-exec{n}", APP, ["-fno-pie", "-mno-direct-extern-access" if n == 1 else "-O2", model[-1]])
        for code in ("pie", "exec"):
            own = build(ref, Path(f"own-{code}{n}"), n, code, False)
            for tag, tool in tools:
                now = n % 2 == 1
                other = build(tool, Path(f"{tag}-{code}{n}"), n, code, now)
                p = subprocess.run([other[-1][1]], timeout=5, check=False)
                require(p.returncode == 42, (tag, code, model, p))
                # The comparison expects the same time of binding.
                for mine, theirs in zip(build(ref, Path(f"own-{tag}{code}{n}"), n, code, now) if now else own, other):
                    follow(mine, theirs)
    # Another library under the same name has one of the variables, but not the rest.
    d = Path("rival")
    jobs = build(tools[0][1], d, 0, "pie", False)
    run(tools[0][1], "-o", d/"rival.so", "-shared", "-soname", "owner.so", "rival.o")
    own = build(ref, Path("own-rival"), 0, "pie", False)
    follow(own[-1], (jobs[-1][0], jobs[-1][1], [d/"rival.so", d/"plain.so"]), failure="link-reference: ")
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    args = parser.parse_args()
    tools = [("gnu", "ld"), ("lld", "ld.lld"), ("bald", str(args.bald.resolve()))]
    ref = args.reference.resolve()
    with tempfile.TemporaryDirectory(prefix="link-threads-") as root, chdir(root):
        total = test(ref, tools)
    print(f"followed {total} thread-local accesses in the files of three linkers and in our own")


if __name__ == "__main__":
    main()
