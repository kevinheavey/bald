"""Which definition a name gets if an alias in an object (N_INDR) competes with another one.
cases.py OUT LINKER... : a linker is NAME=COMMAND, run as `COMMAND args`. `run` as first word runs programs."""
import itertools, os, re, subprocess, sys
from pathlib import Path
ARM = "-arch arm64 -platform_version macos 12.0 14.0".split()
def fn(name, value, extra=""): return f".text\n.globl {name}\n{extra}.p2align 2\n{name}:\n mov w0, #{value}\n ret\n"
TAIL = ".subsections_via_symbols\n"
SOURCES = {
    "main": ".text\n.globl _main\n.p2align 2\n_main:\n stp x29, x30, [sp, #-16]!\n bl _a\n ldp x29, x30, [sp], #16\n ret\n" + TAIL,
    "T": fn("_t", 1) + TAIL, "TW": fn("_t", 1, ".weak_definition _t\n") + TAIL, "U": fn("_u", 3) + TAIL, "UW": fn("_u", 3, ".weak_definition _u\n") + TAIL,
    "A": ".globl _a\n.set _a, _t\n" + TAIL, "A2": ".globl _a\n.set _a, _t\n.text\nl:\n nop\n" + TAIL, "AU": ".globl _a\n.set _a, _u\n" + TAIL,
    "AP": ".private_extern _a\n.globl _a\n.set _a, _t\n" + TAIL,
    "D": fn("_a", 2) + TAIL, "DW": fn("_a", 2, ".weak_definition _a\n") + TAIL, "C": ".comm _a,8,3\n" + TAIL,
}
SETS = [("T", "A"), ("TW", "A"), ("T", "AP"), ("T", "A", "D"), ("TW", "A", "D"), ("T", "A", "DW"), ("TW", "A", "DW"), ("T", "A", "C"), ("TW", "A", "C"), ("T", "A", "A2"), ("TW", "A", "A2"),
        ("T", "U", "A", "AU"), ("TW", "UW", "A", "AU"), ("T", "UW", "A", "AU"), ("T", "AP", "DW"), ("TW", "AP", "DW"), ("T", "A", "LIB"), ("A", "D"), ("A", "DW")]
def main():
    out = Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True); run = "RUN" in os.environ
    linkers = [a.split("=", 1) for a in sys.argv[2:]]
    mc = os.environ.get("MC", "clang -c -arch arm64 -mmacosx-version-min=12.0 -x assembler").split()
    for n, s in SOURCES.items():
        (out / f"{n}.s").write_text(s); subprocess.run([*mc, f"{n}.s", "-o", f"{n}.o"], cwd=out, check=True)
    sysroot = os.environ["SDK"]; syslib = ["-syslibroot", sysroot, "-lSystem"]
    first = linkers[0][1].split()
    subprocess.run([*first, *ARM, "-dylib", "-install_name", str(out.resolve() / "lib.dylib"), "D.o", *syslib, "-o", "lib.dylib"], cwd=out, check=True)
    for case in SETS:
        files = [f for f in case]
        for order in dict.fromkeys(itertools.permutations(files)):
            args = ["main.o"] + ["lib.dylib" if f == "LIB" else f"{f}.o" for f in order]
            row = []
            for name, cmd in linkers:
                exe = out / f"p-{name}"; exe.unlink(missing_ok=True)
                r = subprocess.run([*cmd.split(), *ARM, *args, *syslib, "-o", exe.name], cwd=out, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if r.returncode or not exe.exists():
                    text = "duplicate" if "duplicate" in r.stdout.lower() else "undefined" if "ndefined" in r.stdout else "error: " + r.stdout.strip().replace("\n", " ")[:150]
                elif run:
                    text = str(subprocess.run([str(exe.resolve())]).returncode)
                else:
                    text = found(exe)
                row.append(f"{name}={text}")
            print(" ".join(order).ljust(14), "  ".join(row), flush=True)
def found(exe):
    """The value that `_main` gets: what the function at the target of its call returns."""
    d = subprocess.run([os.environ.get("OBJDUMP", "llvm-objdump-18"), "-d", "--no-show-raw-insn", str(exe)], text=True, stdout=subprocess.PIPE).stdout
    nm = subprocess.run([os.environ.get("NM", "llvm-nm-18"), str(exe)], text=True, stdout=subprocess.PIPE).stdout
    own = re.search(r"^([0-9a-f]+) \w _a$", nm, re.M)
    if own and (at := re.search(rf"^\s*{int(own[1], 16):x}:\s+(.*)$", d, re.M)) and (v := re.search(r"mov\s+w0, #(?:0x)?(\d+)", at[1])): return v[1]
    call = re.search(r"\bbl\s+0x([0-9a-f]+)", d)
    if not call: return "no call"
    at = re.search(rf"^\s*{call[1]}:\s+(.*)$", d, re.M)
    v = at and re.search(r"mov\s+w0, #(?:0x)?(\d+)", at[1])
    return v[1] if v else "stub"
main()
