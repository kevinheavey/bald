"""Check how command exports select archive destructors and dispatch constructors in linked Wasm."""
import argparse
from dataclasses import dataclass
from enum import Enum
from itertools import product
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from reference_lld import EXE, reference_lld


CTORS = "__wasm_call_ctors"
DTORS = "__wasm_call_dtors"


class CtorExport(Enum):
    ABSENT = 0
    REQUIRED = 1
    IF_DEFINED = 2


@dataclass(frozen=True)
class History:
    words: tuple[str, ...] = ()
    ctor_entry: bool = False
    ctor_export: CtorExport = CtorExport.ABSENT
    all_names: bool = False
    dynamic: bool = False


def fixtures(work, bits):
    state = '__attribute__((import_module("host"), import_name("bump"))) extern int bump(int);'
    source = state + """
__attribute__((constructor)) static void init(void) { bump(3); }
void _start(void) {}
__attribute__((visibility("default"))) int run(int a, int b) { return bump(0) + a * 100 + b; }
__attribute__((visibility("default"))) int visible(void) { return 5; }
__attribute__((visibility("hidden"))) int hidden(void) { return 7; }
"""
    compile_c = ["clang", f"--target=wasm{bits}", "-fPIC", "-O1", "-c", "-x", "c", "-"]
    for manual in (False, True):
        extra = "extern void __wasm_call_ctors(void); void initialize(void) { __wasm_call_ctors(); }" if manual else ""
        subprocess.run([*compile_c, "-o", f"main-{int(manual)}.o"], cwd=work, input=source + extra, text=True, check=True)
    subprocess.run([*compile_c, "-o", "dtors.o"], cwd=work, input=state +
                   "void __wasm_call_dtors(void) { bump(11); }", text=True, check=True)
    subprocess.run(["llvm-ar", "rcs", "libdispatch.a", "dtors.o"], cwd=work, check=True)


def check_modules(samples):
    # Instantiate every executable. The two calls expose parameter order, constructor timing and destructor timing.
    script = """
const fs = require("node:fs");
for (const [path, wrapped, ctors, visible, hidden] of JSON.parse(fs.readFileSync(0, "utf8"))) {
    const module = new WebAssembly.Module(fs.readFileSync(path));
    let state = 0;
    const e = new WebAssembly.Instance(module, {host: {bump: n => state += n}}).exports;
    const got = [e.run(2,7), e.run(5,1), typeof e.__wasm_call_ctors === "function",
                 typeof e.visible === "function", typeof e.hidden === "function"];
    const want = [wrapped ? 210 : 207, wrapped ? 518 : 501, ctors, visible, hidden];
    if (ctors) { e.__wasm_call_ctors(); got.push(e.run(0,0)); want.push(3); }
    if (JSON.stringify(got) !== JSON.stringify(want)) throw Error(JSON.stringify({path, got, want}));
}
"""
    subprocess.run(["node", "-e", script], input=json.dumps(samples), text=True, check=True, timeout=120)


def command_export_survey(work, linker):
    named, auto = (work / (name + EXE) for name in ("wasm-ld", "bald"))
    for alias in (named, auto):
        if EXE:
            shutil.copy2(linker, alias)
        else:
            alias.symlink_to(linker)
    commands = [(reference_lld("wasm-ld"),), (named, "--no-fork"), (auto, "--no-fork")]
    modes = [(), ("--pie",), ("--shared",), ("-r",), ("-r", "--shared"), ("--pie", "--no-pie")]
    # Each entry records the effective entry and the explicit/wildcard export requests.
    histories = [
        History(),
        History(("--export-all",), all_names=True),
        History(("-E",), dynamic=True),
        History(("-E", "--no-export-dynamic")),
        History(("-no-export-dynamic", "-export-dynamic"), dynamic=True),
        History(("--export-all", "--no-export-dynamic"), all_names=True),
        History((f"--export={CTORS}",), ctor_export=CtorExport.REQUIRED),
        History(("-export", CTORS, "--export=run"), ctor_export=CtorExport.REQUIRED),
        History(("--export=run", "-export", CTORS), ctor_export=CtorExport.REQUIRED),
        History(("-export-if-defined", CTORS), ctor_export=CtorExport.IF_DEFINED),
        History(("--export-if-defined=absent", f"--export-if-defined={CTORS}"), ctor_export=CtorExport.IF_DEFINED),
        History((f"--export-if-defined={CTORS}", "--export-if-defined=absent"), ctor_export=CtorExport.IF_DEFINED),
        History(("--entry", CTORS), ctor_entry=True),
        History(("-e", CTORS, "--no-entry")),
        History(("-entry", CTORS, "-e", "run", "--no-entry")),
        History(("--no-entry", f"--entry={CTORS}", "--export-all"), ctor_entry=True, all_names=True),
        History(("--no-entry", "--export-dynamic", "--export-all", f"--export={CTORS}"), ctor_export=CtorExport.REQUIRED, all_names=True, dynamic=True),
    ]
    inventory = Path(__file__).resolve().parents[1] / "crates/bald-wasm-args/tests/data/option-effects.txt"
    families = {"entry", "export-all", "export-dynamic", "export-symbol", "optional-export"}
    expected_words = {word for row in inventory.read_text().splitlines()
                      if (parts := row.split()) and parts[0] in families for word in parts[1:]}
    exercised = {word.split("=")[0] for history in histories for word in history.words if word.startswith("-")}
    if exercised != expected_words:
        raise ValueError(("export and entry spelling inventory changed", exercised ^ expected_words))
    links = executed = 0
    for bits in (32, 64):
        fixtures(work, bits)
        samples = []
        for mode, manual, history in product(modes, (False, True), histories):
            partial = "-r" in mode
            shared = "--shared" in mode
            args = [f"-mwasm{bits}", "--experimental-pic", "--threads=1", "--export=run", *mode, *history.words,
                    "--why-extract=why.txt", f"main-{int(manual)}.o", "libdispatch.a"]
            explicit = history.ctor_export != CtorExport.ABSENT
            pulled = not (partial or shared or manual or history.ctor_entry or explicit)
            for command in commands:
                links += 1
                out = work / f"result-{links}.wasm"
                report = work / "why.txt"
                report.unlink(missing_ok=True)
                result = subprocess.run([*command, *args, "-o", out], cwd=work, capture_output=True, text=True, timeout=30)
                error = None
                if partial and history.ctor_entry:
                    error = "entry point specified for relocatable output file"
                elif partial and history.ctor_export == CtorExport.REQUIRED:
                    error = f"symbol exported via --export not found: {CTORS}"
                if error:
                    lines = [re.sub(r"^.*?: error(?:\[[^]]+\])?: ", "", line) for line in result.stderr.splitlines()]
                    if result.returncode != 1 or out.exists() or lines != [error]:
                        raise ValueError((command, args, result.returncode, lines, out.exists()))
                    continue
                if result.returncode or result.stderr or out.read_bytes()[:8] != b"\0asm\x01\0\0\0":
                    raise ValueError((command, args, result.returncode, result.stderr))
                rows = report.read_text().splitlines()
                expected = ["reference\textracted\tsymbol"]
                if pulled:
                    expected.append(f"<internal>\tlibdispatch.a(dtors.o)\t{DTORS}")
                if rows != expected:
                    raise ValueError((command, args, rows, expected))
                if not mode or mode[-1] == "--no-pie":
                    samples.append([str(out), pulled and not history.all_names, history.ctor_entry or explicit or history.all_names,
                                    history.dynamic or history.all_names, history.all_names])
        check_modules(samples)
        executed += len(samples)
    return links, executed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        links, executed = command_export_survey(Path(directory), args.linker.resolve(strict=True))
    print(f"Checked {links} Wasm links and ran {executed} command modules.")
