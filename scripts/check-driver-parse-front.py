"""Check the parse_options front path, including the two ULLBC projections.

In a fresh directory $work, use the same pinned fork and checkout throughout:

scripts/check-crates-aeneas.py --format args --keep "$work/front" "$fork" args-parser
scripts/check-crates-aeneas.py --format elf --clean-only --keep "$work/read" "$fork" args
python3 scripts/check-driver-parse-front.py "$fork" "$work/front" "$work/read"

The catalog checks the functional mutation. Here we join its clean translations
with the existing command reader and compile the MIR proofs in both modes.
"""
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


runner = runpy.run_path(str(Path(__file__).with_name("check-crates-aeneas.py")))
source = runner["SRC"]


def control(mode, work, name, root, functions):
    # Recover Cargo's real rustc invocation for this crate and overflow mode.
    mode.extract(name, {"roots": [root]}, work)
    env, command = mode.commands[name]
    mir = work / f"{name}.ullbc"
    target = functions[0][1].split("::", 1)[1]
    mode.run(mode.tree, mode.tools["charon"], "rustc", "--preset=aeneas", "--sysroot", "default",
             "--no-doc-comments", "--ullbc", "--start-from", f"crate::{target}", "--dest-file", mir,
             "--", *command, **env)
    flags = [arg for label, path in functions
             for arg in ("-control-function", f"{label}={path}", "-control-data", label)]
    mode.run(work, mode.tools["aeneas"], "-backend", "lean", "-lean-control", "-dest", ".", *flags, mir)


def verify(fork, front, read, work):
    tools = runner["tools"](fork)
    reference = read / "elf/reference"
    extra = work / "reference"
    extra.mkdir()

    def compile_module(path, out, search):
        print(path.stem, flush=True)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)))
        subprocess.run([tools["lean"], "-DwarningAsError=true", "-o", out / path.with_suffix(".olean").name,
                        path.name], cwd=path.parent, env=env, check=True)

    def require(name):
        path = runner["REFERENCE"] / f"{name}.lean"
        if not path.exists() or any((d / f"{name}.olean").exists() for d in [reference, extra]):
            return
        for dep in runner["imports"](path):
            require(dep)
        compile_module(path, extra, [extra, reference])

    require("DriverStripParity")
    require("DriverGnuDomainExamples")
    for checks in (True, False):
        mode = runner["Mode"](checks, tools, work, reference)
        print(mode.out.name, flush=True)
        here = mode.out / "proof"
        here.mkdir()
        parse = "bald_args_parser::parse_options"
        control(mode, here, "args-parser", "crate::last_wins_grammar", [
            ("parse", parse), ("grammarGnu", parse + "::{promoted_const#29}"),
            ("searchEarly", parse + "::{promoted_const#30}")])
        control(mode, here, "args-pe-gnu", "crate::switch::before_ambiguous", [
            ("ambig", "bald_args_pe_gnu::switch::before_ambiguous")])
        elf = read / "elf"
        args = front / "args"
        search = [here, args / mode.out.name / "args-parser/clean", args / "modules",
                  *sorted((elf / mode.out.name).glob("*/clean")), elf / "modules", extra, reference, tools["libs"]]
        shutil.copy(source / "control/ControlChunks.lean", here)
        for path in source.glob("DriverParseFront*.lean"):
            shutil.copy(path, here)
        for name in ["ControlChunks", "Control_bald_args_parser", "Control_bald_args_pe_gnu",
                     "DriverParseFront", "DriverParseFrontControls", "DriverParseFrontCaller",
                     "DriverParseFrontAmbiguous", "DriverParseFrontRead", "DriverParseFrontStart"]:
            compile_module(here / f"{name}.lean", here, search)


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    with TemporaryDirectory() as tmp:
        verify(*(Path(p).resolve() for p in sys.argv[1:]), Path(tmp))
