"""Verify the ordinary prepare_population reporting calls, in both modes.

    python3 verification/driver_quiet_reports.py ~/aeneas

Use the pinned caller MIR projection and the normal Charon ULLBC programs
of the callees. Trust rustc, Charon, the Aeneas control and typed write
projections, and the existing eager caller conventions (including Try,
Context, slice operations and normal drops). As in the caller projection
we use a native 64-bit target. No claim about timing-enabled execution,
unwind edges, selection, or materialization.
"""
import argparse
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile

import driver_eager_population as eager
from proof_mir import ROOT, check, emit_mir

MANIFEST = """elf-reports +write bald_elf_reports::write_extraction_reports
elf-symbol-trace +command bald_elf_symbol_trace::command_line
elf-symbol-trace +report bald_elf_symbol_trace::report
elf-symbol-trace +visit bald_elf_symbol_trace::visit
timing +enabled Timer}::enabled
timing +exclude Timer}::exclude
timing +phase Timer}::phase
elf-archive-prepare +entry prepare_population::{closure*}::*::call_once @options.reports.why_extract.is_some() &&
"""
PACKAGES = list(dict.fromkeys("bald-" + line.split()[0] for line in MANIFEST.splitlines()))
MODULES = ["DriverQuietReports" + suffix for suffix in ("Mir", "Bodies", "", "Controls")]


def control(fork, directory):
    """Run exactly the frontend and control backend used by check-aeneas."""
    (directory / "manifest").write_text(MANIFEST)
    command = """
set -euo pipefail
root=$1
charon=$2/charon/bin/charon
aeneas=$2/bin/aeneas
shift 2
source "$root/scripts/aeneas-control.sh"
control_environment
export CARGO_TARGET_DIR=$PWD/charon-target
args=()
for package; do args+=(-p "$package"); done
frontend --ullbc --dest "$PWD" -- --locked --no-default-features --lib "${args[@]}"
for package; do control_program "$aeneas" manifest "$package"; done
"""
    subprocess.run(["bash", "-c", command, "_", ROOT, fork, *PACKAGES], cwd=directory, check=True)


def route(mir, patch, checked):
    """Retain the contiguous reporting portion of the verified caller verbatim."""
    source = eager.project(mir, patch, checked)
    start = "  guard (!(c.backrefs))\n"
    end = "  let fresh := !s.order.isEmpty\n"
    check(source.count(start) == source.count(end) == 1, "ambiguous report cut")
    body = source[source.index(start):source.index(end)]
    check(body.endswith("\n") and "guard (c.traceReturns " in body, "missing trace call")
    # The caller projection checks all captures. Narrow its wildcard for
    # the filter callback to the very closure selected by the ULLBC manifest.
    capture = eager.closure(mir, 13)
    test = eager.function(mir, "prepare_population::{closure#13}::{closure#0}")
    loc = eager.location(test)
    check(f"_5 = {loc} {{ options__reports__why_extract: copy _9, undefined: copy _10 }};" in capture
          and f"filter::<{loc}>(move _4, move _5)" in capture, "wrong entry filter")
    # The destructor of the slice map on command_line's fast path is
    # inert for this particular captureless iterator.
    caller = eager.function(mir, "prepare_population")
    check(re.search(r"= command_line::<'_, std::iter::Map<std::slice::Iter<'_, Name>, "
                    r"\{closure@[^}]+\}>>\(", caller), "changed forced iterator")
    return source, """import DriverEagerPopulation

namespace DriverQuietReports
open DriverEagerPopulation

def reportCut {α : Type} (c : Calls α) (population : List α) (s : Selection) :
    Option (List Nat × Option (List Nat)) := do
""" + body + """  return (counts, archiveMembers)

end DriverQuietReports
"""


def reject_rerouting(mir, patch, checked):
    caller = eager.function(mir, "prepare_population")
    capture = eager.closure(mir, 13)
    for part, before, after in [
        (capture, "why_extract: copy (*_11)", "why_extract: copy (*_12)"),
        (capture, "count_symbols: copy (*_14)", "count_symbols: copy (*_15)"),
        (capture, "options__reports__why_extract: copy _9", "options__reports__why_extract: copy _10"),
        (caller, "no_retag copy (_5.2: &[std::string::String])",
         "no_retag copy ((_5.6: bald_elf_reports::ExtractionReports<'_>).9: &[std::string::String])"),
    ]:
        count = part.count(before)
        check(count == (2 if part == caller else 1), f"stale mutation {before}")
        for i in range(count):
            offset = [m.start() for m in re.finditer(re.escape(before), part)][i]
            edited = part[:offset] + after + part[offset + len(before):]
            try:
                route(mir.replace(part, edited), patch, checked)
            except ValueError:
                continue
            raise ValueError(f"accepted rerouting {before} at {offset}")


def compile_module(directory, libs, module):
    source = module + ".lean"
    result = subprocess.run(["lean", "-DwarningAsError=true", "-o", module + ".olean", source],
                            env=dict(os.environ, LEAN_PATH=os.pathsep.join([str(directory), libs])),
                            cwd=directory, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end="")
    result.check_returncode()
    for theorem in re.findall(r"^#print axioms (\w+)$", (directory / source).read_text(), re.M):
        audit = re.search(r"'DriverQuietReports(?:\.\w+)*\." + theorem +
                          r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", result.stdout)
        check(audit, "missing audit " + theorem)
        if audit[1]:
            check(set(re.split(r",\s*", audit[1])) <= {"propext", "Classical.choice", "Quot.sound"},
                  "unexpected axioms " + theorem)


def verify(fork, base):
    lean = fork / "backends/lean"
    subprocess.run([ROOT / "scripts/check-aeneas-build.sh", fork], check=True)
    subprocess.run([ROOT / "scripts/check-lean-version.sh", lean / "lean-toolchain"], check=True)
    libs = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=lean, text=True).strip()
    version = subprocess.check_output(["rustc", "--version"], cwd=ROOT, text=True)
    pin = re.search(r'channel = "(.*?)"', (ROOT / "rust-toolchain.toml").read_text())[1]
    check(version.split()[1] == pin and struct.calcsize("P") == 8 and not os.getenv("CARGO_BUILD_TARGET"), version)
    os.environ.pop("BALD_MIR_DIR", None)
    for mode in ["true", "false"]:
        directory = base / mode
        directory.mkdir()
        print(f"dev overflow-checks={mode} debug-assertions={mode}", flush=True)
        os.environ.update(CARGO_PROFILE_DEV_OVERFLOW_CHECKS=mode, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=mode)
        control(fork, directory)
        paths = []
        for package in ["bald-elf-archive-prepare", "bald-elf-archive-patch"]:
            path = directory / (package + ".mir")
            emit_mir(package, path)
            paths.append(path.read_text())
        args = (*paths, mode == "true")
        caller, cut = route(*args)
        reject_rerouting(*args)
        (directory / "DriverEagerPopulationMir.lean").write_text(caller)
        (directory / "DriverQuietReportsRoute.lean").write_text(cut)
        for suffix in ("Types", "Mir", ""):
            eager.compile_lean(directory, directory, suffix)
        for package in PACKAGES:
            compile_module(directory, libs, "Control_" + package.replace("-", "_"))
        compile_module(directory, libs, "DriverQuietReportsRoute")
        for module in MODULES:
            source = module + ".lean"
            (directory / source).write_bytes((ROOT / "verification" / source).read_bytes())
            compile_module(directory, libs, module)
        print(f"{mode}: quiet reports, audits and five caller mutations passed", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fork", type=Path)
    parser.add_argument("--keep", type=Path)
    options = parser.parse_args()
    if options.keep:
        destination = options.keep.resolve()
        check(not destination.is_relative_to(ROOT), "keep output outside Git")
        destination.mkdir()
        verify(options.fork.resolve(), destination)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            verify(options.fork.resolve(), Path(tmp))
