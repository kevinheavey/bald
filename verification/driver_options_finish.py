"""Check the two finish_options calls using dev MIR and retained ELF args proofs.

python3 -B verification/driver_options_finish.py KEEP/elf /tmp/F

Use normal MIR edges, including Rust Err, with standard option, iterator,
path conversion (UTF-8 on Unix), vector and derived equality semantics.
Pin all normal blocks of each lowering rule, including dead temporaries.
The opaque calls are Path equality, sdk_from_root and the native error
formatter. None is called on the direct success path. No unwind claim.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from textwrap import indent

import driver_parsed_state_extract as parsed
from proof_mir import ROOT, check, emit_mir


def read(mir, name):
    pat = r"^(?:fn|const) (?:<impl at [^>\n]+>::)?" + re.escape(name)
    sig, body = one(
        re.findall(pat + r"(\([^\n]+|: [^\n]+) \{\n(.*?)^\}", mir, re.M | re.S))
    rows = re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", body, re.M | re.S)
    code = {int(i): " ".join(b.split()) for i, b in rows}
    check(0 in code and len(code) == len(rows), name)
    return sig, code


def one(matches):
    value, = matches
    return value


def digest(sig, code):
    text = sig + "\n" + "\n".join(f"{i} {b}" for i, b in code.items())
    return hashlib.sha256(text.encode()).hexdigest()


def inputs(mirs):
    for crate, name, closures, promoted in [
        ("macho", "finish_syslibroots", 2, True),
        ("state", "finish_default_dirlist", 1, False),
        ("common", "check_partial", 0, True),
        ("state", "finish_options", 0, False),
        ("native", "finish_options", 1, False),
    ]:
        names = [name] + [name + "::{closure#" + str(i) + "}" for i in range(closures)]
        if promoted:
            names.append(name + "::promoted[0]")
        for fn in names:
            sig, code = read(mirs[crate], fn)
            normalized = dict(code)
            if crate == "state" and fn == "finish_options":
                # Keep both neighboring gold fields and both gdb writes
                # expressible for the proof-level controls.
                normalized[15] = re.sub(r"\.1[34]: bool", ".14: bool", code[15])
                normalized[34] = code[34].replace("const true", "const false")
            yield crate + "::" + fn, code, digest(sig, normalized)


PINS = {
    "macho::finish_syslibroots": "dfbd3f37f3ab70a76b612ad33586925e91fc170bdf1abb10bef9de5339768e4c",
    "macho::finish_syslibroots::{closure#0}": "bca858ba116c8dafe3799ed43bbdcb73aa31a5db42a9cdd8e5726a2273822fe3",
    "macho::finish_syslibroots::{closure#1}": "bc7f06e71b9e1757d7b29a8a7bd960236cb47013f99a0d4290464d11e719b56f",
    "macho::finish_syslibroots::promoted[0]": "2a0d81c0400cf927b6ffff5a8369dfee50fa7ac21eea47c1033b34c4c3ba8dab",
    "state::finish_default_dirlist": "8549e9cb7daa43b678be265ab1ee981d4a08618c151fd075b8676be2bd4099a5",
    "state::finish_default_dirlist::{closure#0}": "af367390a70b13f1a046c3af30d9a9a631449418763b9b7ac7f402279dbfe28a",
    "common::check_partial": "ec42e1309d6265cf7a0e2d5b241733422e7a5480f76f303bc6593f760739e99c",
    "common::check_partial::promoted[0]": "8938954d54aa474da7184c936999c8a911ba2e3a3abbf8c4d36e3d51ded9fb1b",
    "state::finish_options": "4e7bb25883a48c1df26f3ec4c8207dd851888987207c48ca39a852f26baba3d9",
    "native::finish_options": "760dd8ec2521987d63d6b1c3ead872d86e08bb691b68c8e8a6b02c2f8dff5976",
    "native::finish_options::{closure#0}": "616c15944040f31867592df125d6648e560d8239f404c00b0b7689cffa02fc57",
}


def layouts():
    for crate, ty, fields in [
        ("state", "ParseState", {1: "input", 2: "common", 4: "elf_link", 6: "diagnostics",
                                 7: "macho", 14: "optimization"}),
        ("state", "CommonState", {0: "args", 2: "icf", 3: "mode", 13: "gold_or_mold", 14: "gold"}),
        ("state", "DiagnosticsState", {0: "args"}),
        ("state", "OptimizationState", {0: "args"}),
        ("state", "ElfLinkState", {1: "args"}),
        ("state", "InputState", {2: "lib_dirs", 10: "default_dirlist"}),
        ("common", "CommonArgs", {8: "strip_all", 9: "strip_debug"}),
        ("elf", "OptimizationArgs", {30: "gold"}),
        ("elf", "LinkingArgs", {26: "export_dynamic"}),
        ("elf", "DiagnosticsArgs", {12: "gdb_index"}),
        ("macho", "MachoArgs", {38: "syslibroot", 39: "platform", 77: "ld64_syntax", 80: "output_option"}),
        ("macho", "PlatformOptions", {0: "version", 2: "sdk_version", 3: "source"}),
    ]:
        parsed.fields(crate, ty, fields)


def capture(pattern, line):
    return one(re.findall(pattern, line))


def literal(line):
    return capture(r'const ("[^"]+")', line)


def helpers(code):
    roots = code["macho::finish_syslibroots"]
    root = literal(code["macho::finish_syslibroots::{closure#0}"][0])
    legacy = capture(r"PlatformSource::(\w+)", code["macho::finish_syslibroots::promoted[0]"][0])
    limit = capture(r"Ne\(move _14, const (\d+)_u32", roots[9])
    dirs = code["state::finish_default_dirlist"]
    prefix = literal(dirs[3])
    delim = capture(r"const '(.)'", dirs[6])
    icf = code["common::check_partial"]
    none = capture(r"IcfArg::(\w+)", code["common::check_partial::promoted[0]"][0])
    return f"""import Args

namespace DriverOptionsFinish
open Aeneas Aeneas.Std Result bald_args
open bald_args_output_mode (OutputMode)
variable {{σ : Type}} [Foreign σ]

abbrev PS (σ : Type) [Foreign σ] := bald_args_state.ParseState (σ := σ)
abbrev Exit (σ : Type) [Foreign σ] := Result (core.result.Result Unit Str × PS σ)

structure Roots where
  samePath : std.path.PathBuf → Str → Bool
  sdk : std.path.PathBuf → Option Std.U32

def syslibroots (ops : Roots) (m : bald_args_macho.MachoArgs) :=
  let xs := if m.syslibroot.val.getLast?.any (fun p => ops.samePath p (toStr {root}))
            then alloc.vec.Vec.new _ else m.syslibroot
  let next := {{ m with syslibroot := xs }}
  match m.platform.source with
  | .{legacy} =>
    if m.platform.sdk_version.isNone && m.platform.version.1 != {limit}#u32 then
      match xs.val.head?.bind ops.sdk with
      | none => next
      | some v => {{ next with platform.version := (m.platform.version.1,m.platform.version.2.1,v) }}
    else next
  | _ => next

def addDir (v : alloc.vec.Vec std.path.PathBuf) (text : String) :
    Result (alloc.vec.Vec std.path.PathBuf) :=
  if h : text.toByteArray.size ≤ U32.max then alloc.vec.Vec.push v (toStr text h).val
  else fail .integerOverflow

def dirlist (i : bald_args_state.InputState) : Result bald_args_state.InputState := do
  let taken := {{ i with default_dirlist := none }}
  match i.default_dirlist with
  | none => ok taken
  | some raw =>
    let text := if raw.startsWith {prefix} then (raw.drop {len(prefix)-2}).toString else raw
    let dirs := (text.splitOn "{delim}").filter (fun x => !x.isEmpty)
    let v ← dirs.foldlM addDir i.lib_dirs
    ok {{ taken with lib_dirs := v }}

def checkPartial (icf : bald_args_common.IcfArg) (gdb : Bool) : core.result.Result Unit Str :=
  if gdb then .Err (toStr {literal(icf[1])})
  else match icf with
  | .{none} => .Ok ()
  | _ => .Err (toStr {literal(icf[4])})
"""


def state(code):
    """Emit the reachable DAG in reverse order, folding calls with their
    switches and the two Try branches with their residual continuations.
    Keep the post-state on both return constructors."""
    b = code["state::finish_options"]

    def target(i):
        return int(capture(r"(?:return: |goto -> )bb(\d+)", b[i]))

    def call(i):
        return capture(r"OutputMode::(\w+)\(", b[i])

    def step(i):
        return f"step{i} s"

    def switch(i, cond):
        no, yes = re.search(r"\[0: bb(\d+), otherwise: bb(\d+)\]", b[i]).groups()
        return f"if {cond} then {step(yes)} else {step(no)}"

    def tried(i, expr):
        branch = target(target(i))
        ok, err = re.search(r"\[0: bb(\d+), 1: bb(\d+),", b[branch]).groups()
        check("::from_residual" in b[int(err)] and target(int(err)) == 36, "wrong residual")
        return f"match {expr} with\n| .Ok _ => {step(ok)}\n| .Err e => ok (.Err e,s)"

    defs = []
    gold = {13: "gold_or_mold", 14: "gold"}[int(capture(r"\.(1[34]): bool", b[15]))]
    guards = {1: "macho.ld64_syntax", 19: "common.gold_or_mold", 20: "common.gold",
              29: "elf_link.args.export_dynamic", 30: "macho.ld64_syntax", 31: "common.gold_or_mold"}
    for i in (35, 34, 33, 32, 31, 30, 29, 21, 20, 19, 17, 15, 14, 9, 8, 6, 4, 2, 1):
        if i == 35:
            body = "ok (.Ok (),s)"
        elif i in (8, 32):
            body = f"ok (.Err (toStr {literal(b[i])}),s)"
        elif i == 34:
            value = capture(r"= const (true|false);", b[i])
            body = f"step{target(i)} {{ s with diagnostics.args.gdb_index := {value} }}"
        elif i == 33:
            a, d = re.search(r"\(const (\w+), const (\w+)\)", b[i]).groups()
            body = f"step{target(i)} {{ s with common.args.strip_all := {a}, common.args.strip_debug := {d} }}"
        elif i in guards:
            body = switch(i, "s." + guards[i])
        elif i == 21:
            body = ("let icf ← bald_args_state.IcfRequest.mode s.common.icf\n"
                    "let gdb := if s.common.gold_or_mold then false else s.diagnostics.args.gdb_index\n"
                    + tried(25, "checkPartial icf gdb"))
        elif i == 14:
            body = f"let v ← dirlist s.input\nstep{target(i)} {{ s with input := v }}"
        elif i == 9:
            macho = capture(r"const (\w+)\)", b[i])
            body = f"let tested ← OutputMode.{call(i)} s.common.mode {macho}\n" + tried(i, "tested")
        elif i == 2:
            body = switch(target(i), "s.macho.output_option.isSome")
        else:
            body = f"let s := {{ s with optimization.args.gold := s.common.{gold} }}\n" if i == 15 else ""
            body += f"let cond ← OutputMode.{call(i)} s.common.mode\n" + switch(target(i), "cond")
        defs.append(f"def step{i} (s : PS σ) : Exit σ := do\n" + indent(body, "  "))
    defs.append(f"def finishState (ops : Roots) (s : PS σ) : Exit σ :=\n"
                f"  step{target(0)} {{ s with macho := syslibroots ops s.macho }}")
    return "\n\n".join(defs)


def wrapper(code):
    b = code["native::finish_options"]
    c = code["native::finish_options::{closure#0}"]
    check("ParseState::<'_>::finish_options(copy _1)" in b[0] and "::map_err" in b[1], "wrapper")
    check("error(copy _5, move _3, move _4, copy _2)" in c[0], "formatter")
    return """
/-- The callback receives the mutated state, not the state at entry. -/
def finishOptions {ε : Type} (ops : Roots) (error : PS σ → Bool → Bool → Str → ε)
    (s : PS σ) (gnuPe linking : Bool) : Result (core.result.Result Unit ε × PS σ) := do
  let (r,t) ← finishState ops s
  match r with
  | .Ok _ => ok (.Ok (),t)
  | .Err e => ok (.Err (error t gnuPe linking e),t)

end DriverOptionsFinish
"""


def generate(mirs):
    code = {}
    for name, blocks, sig in inputs(mirs):
        check(sig == PINS[name], f"MIR drift in {name}: {sig}")
        code[name] = blocks
    return "\n".join([helpers(code), state(code), wrapper(code)])



def replace(mirs, crate, old, new):
    check(mirs[crate].count(old) == 1, f"expected unique mutation site: {old}")
    return {**mirs, crate: mirs[crate].replace(old, new)}


def controls(mirs):
    for crate, old, new in [
        ("native", "finish_options(copy _1)", "finish_options(copy _2)"),
        ("native", "state: move _6, gnu_pe: move _7", "state: move _6, gnu_pe: move _8"),
        ("native", "error(copy _5, move _3, move _4, copy _2)", "error(copy _5, move _4, move _3, copy _2)"),
        ("macho", '_6 = const "/";', '_6 = const ".";'),
        ("macho", "Vec::<PathBuf>::clear(move _7)", "Vec::<PathBuf>::clear(move _5)"),
        ("macho", "Ne(move _14, const 6_u32)", "Eq(move _14, const 6_u32)"),
        ("macho", "sdk_from_root(copy _3)", "sdk_from_root(copy _2)"),
        ("state", "MachoArgs::finish_syslibroots(move _3)", "MachoArgs::finish_syslibroots(move _1)"),
        ("state", "check_shared_pie(move _14, const false)", "check_shared_pie(move _14, const true)"),
        ("state", "InputState::<'_>::finish_default_dirlist(move _18)", "InputState::<'_>::finish_default_dirlist(move _3)"),
        ("state", 'copy _8, const "P,"', 'copy _8, const "Q,"'),
        ("state", "switchInt(move _20) -> [0: bb35, otherwise: bb17]", "switchInt(move _20) -> [0: bb17, otherwise: bb35]"),
        ("state", "IcfArg::check_partial(move _28, move _30)", "IcfArg::check_partial(move _28, const false)"),
        ("state", "_40 = (const false, const false)", "_40 = (const false, const true)"),
        ("common", '"-r and --icf may not be used together"', '"icf ignored"'),
    ]:
        changed = replace(mirs, crate, old, new)
        try:
            generate(changed)
        except ValueError as exc:
            check("MIR drift" in str(exc), str(exc))
            print("rejected", old)
        else:
            raise ValueError(f"accepted {new}")


def reject_proof(work, mirs, old, new, theorem):
    """The other bool operand/write is translatable. Check the affected
    theorem itself rejects it, after successful compilation of changed MIR."""
    changed = replace(mirs, "state", old, new)
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        previous = os.environ["LEAN_PATH"]
        os.environ["LEAN_PATH"] = os.pathsep.join([tmp, previous])
        try:
            (directory / "DriverOptionsFinishMir.lean").write_text(generate(changed))
            parsed.compile_module(directory, "DriverOptionsFinishMir")
            name = "DriverOptionsFinish.lean"
            source = (work / name).read_text()
            (directory / name).write_text(source)
            run = subprocess.run([*parsed.LEAN, name], text=True, cwd=directory,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            line = re.search(r"DriverOptionsFinish\.lean:(\d+):\d+: error: unsolved goals", run.stdout)
            check(run.returncode == 1 and line, run.stdout)
            before = source.splitlines()[:int(line[1])]
            check(re.findall(r"^theorem (\w+)", "\n".join(before), re.M)[-1] == theorem, run.stdout)
            print("Lean rejected", new, "at", theorem, flush=True)
        finally:
            os.environ["LEAN_PATH"] = previous


def examples(folder):
    # Independent of Rust overflow checks. Compile once for both translations.
    for name in ("DriverGnuDomain LinkShared LinkSharedFiles SystemExampleCommand SystemExampleOpen "
                 "SystemExampleRead SparseFile SparseNumber DriverPositiveExampleInput DriverStripParity DriverRouteEvidenceArgs "
                 "DriverGnuDomainExamples").split():
        subprocess.run([*parsed.LEAN, "-o", folder / (name + ".olean"), name + ".lean"],
                       cwd=ROOT / "verification", check=True)


def verify(work, mirs, checked):
    controls(mirs)
    (work / "DriverOptionsFinishMir.lean").write_text(generate(mirs))
    parsed.compile_module(work, "DriverOptionsFinishMir")
    # Generate fresh unmutated parser imports, never the last negative control.
    (work / "DriverParsedStateNotesMir.lean").write_text(
        parsed.notes.extract(mirs["script-files"], mirs["pe-gnu"], checked))
    parsed.compile_module(work, "DriverParsedStateNotesMir")
    parsed.compile_module(work, "DriverParsedStateNotes", 1)
    (work / "DriverParsedStateMir.lean").write_text(parsed.generate(mirs, checked))
    parsed.compile_module(work, "DriverParsedStateMir")
    for name, count in [
        ("DriverParsedState", 8), ("CommandCases", 0), ("DriverParsedStateCommand", 3),
        ("DriverParsedStatePrefix", 1), ("DriverParsedStateDirect", 3),
        ("DriverOptionsFinish", 7), ("DriverOptionsFinishRead", 2), ("DriverOptionsFinishReady", 2),
        ("DriverOptionsFinishDirect", 3), ("DriverOptionsFinishPC", 2), ("DriverOptionsFinishControls", 0),
    ]:
        print(name, flush=True)
        parsed.compile_module(work, name, count)
    reject_proof(work, mirs, "_19 = copy (((*_1).2: CommonState<'_>).14: bool)",
                 "_19 = copy (((*_1).2: CommonState<'_>).13: bool)", "executable")
    field = "bald_args_elf::DiagnosticsArgs).12: bool) = const "
    reject_proof(work, mirs, field + "false", field + "true", "relocatable")


def run(root, fork):
    os.chdir(ROOT)
    os.environ.pop("BALD_MIR_DIR", None)
    os.environ.pop("LEAN_PATH", None)
    lean = fork / "backends/lean"
    subprocess.run([ROOT / "scripts/check-aeneas-build.sh", fork], check=True)
    subprocess.run([ROOT / "scripts/check-lean-version.sh", lean / "lean-toolchain"], check=True)
    subprocess.run(["rustc", "--version"], check=True)
    libs = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=lean, text=True).strip()
    layouts()
    parsed.layouts()
    with tempfile.TemporaryDirectory() as tmp:
        shared = Path(tmp)
        os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [shared, root / "reference", libs]))
        examples(shared)
        for checked in (True, False):
            flag = str(checked).lower()
            mode = "checked" if checked else "unchecked"
            print(mode, flush=True)
            work = shared / mode
            work.mkdir()
            dirs = list((root / mode).glob("*/clean"))
            check(root / mode / "args/clean" in dirs, "expected clean ELF args catalog")
            os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [
                work, shared, *dirs, root / "modules", root / "reference", libs]))
            os.environ.update(CARGO_PROFILE_DEV_OVERFLOW_CHECKS=flag, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=flag)
            mirs = {}
            for crate in ("native", "state", "macho", "common", *parsed.CRATES):
                path = work / (crate + ".mir")
                emit_mir("bald-args-" + crate, path)
                mirs[crate] = path.read_text()
            verify(work, mirs, checked)
            print("PASS", mode, flush=True)


if __name__ == "__main__":
    run(*(Path(x).resolve() for x in sys.argv[1:]))
