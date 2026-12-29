"""Check the GNU return slice against fresh dev MIR and the retained ELF args catalog.

python3 verification/driver_parsed_state_extract.py KEEP/elf /tmp/F

Like driver_settle_extract, only normal edges are covered. Reject unknown
statements, calls or continuations. Trust rustc's MIR, standard operations,
derived Driver equality, non-unwinding drops and the usual UTF-8 view.
The entry registers are the arguments and result of words::start. Other
parser paths end at their actual handoff. No production code is patched.
"""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import driver_parsed_state_front as front
import driver_parsed_state_notes as notes
from proof_mir import ROOT, check, emit_mir


def function(mir, name):
    prefix = r"(?:<impl at [^>\n]+>::)?" + re.escape(name)
    found = re.findall("^fn " + prefix + r"\([^\n]*\{(.*?)^\}", mir, re.M | re.S)
    check(len(found) == 1, f"expected one {name}")
    body, = found
    rows = re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", body, re.M | re.S)
    code = {k: " ".join(b.split()) for k, b in rows}
    check(len(rows) == len(code) and "0" in code, f"bad blocks in {name}")
    return body, code


def exact(value, pat):
    pattern = re.escape(pat).replace("NUM", r"(\d+)").replace("BOOL", "(true|false)")
    match = re.fullmatch(pattern, value)
    check(match, f"unexpected MIR {value}")
    return match.groups()


def fields(crate, ty, required):
    src = (ROOT / "crates" / ("bald-args-" + crate) / "src/lib.rs").read_text()
    body, = re.findall(r"^pub struct " + ty + r"\b[^\n]*\{(.*?)^\}", src, re.M | re.S)
    names = re.findall(r"^    (?:pub(?:\([^)]*\))? )?(\w+):", body, re.M)
    for i, name in required.items():
        check(names[i] == name, f"{ty}.{i} no longer {name}")


def layouts():
    fields("state", "ParseState", {0: "relink_ignored_args", 2: "common", 3: "elf_layout", 4: "elf_link"})
    fields("state", "CommonState", {3: "mode", 4: "aux_hash", 12: "cross_driver_options", 16: "information"})
    fields("state", "ElfLinkState", {6: "reports"})
    fields("exports", "Reports", {20: "nameless"})
    fields("state", "ElfLayoutState", {0: "args"})
    fields("elf", "LayoutArgs", {22: "package_metadata"})
    fields("gnu-defaults", "Information", {1: "output_format"})
    fields("diagnostics", "Diagnostics", {10: "name_style"})


def style(mir, checked):
    # With no kept names position is None and the range is empty.
    _, b = function(mir, "keep_names")
    i, = exact(b["0"], "_5 = core::slice::<impl [bool]>::iter(copy _2) -> [return: bbNUM, unwind continue];")
    closure = "{closure@crates/bald-args-diagnostics/src/lib.rs:436:43: 436:51}"
    i, = exact(b[i], "_4 = &mut _5; _3 = <std::slice::Iter<'_, bool> as Iterator>::position::<" + closure +
               ">(move _4, const ZeroSized: " + closure + ") -> [return: bbNUM, unwind continue];")
    i, = exact(b[i], "_8 = PtrMetadata(copy _2); _7 = std::ops::Range::<usize> { start: const 0_usize, end: move _8 }; "
               "_6 = <std::ops::Range<usize> as IntoIterator>::into_iter(move _7) -> [return: bbNUM, unwind continue];")
    i, = exact(b[i], "_9 = move _6; goto -> bbNUM;")
    i, = exact(b[i], "_11 = &mut _9; _10 = <std::ops::Range<usize> as Iterator>::next(copy _11) "
               "-> [return: bbNUM, unwind continue];")
    i, _, _ = exact(b[i], "_12 = discriminant(_10); switchInt(move _12) -> [0: bbNUM, 1: bbNUM, otherwise: bbNUM];")
    i, = exact(b[i], "_27 = &_3; _0 = Option::<usize>::is_some(move _27) -> [return: bbNUM, unwind continue];")
    exact(b[i], "return;")
    _, b = function(mir, "set_lld")
    i, = exact(b["0"], "_4 = &((*_1).10: std::sync::atomic::Atomic<u8>); _5 = std::sync::atomic::Ordering::Relaxed; "
               "_3 = Atomic::<u8>::load(move _4, move _5) -> [return: bbNUM, unwind continue];")
    mask, i = exact(b[i], "_7 = &((*_1).10: std::sync::atomic::Atomic<u8>); _10 = Not(const NUM_u8); "
                    "_9 = BitAnd(copy _3, move _10); _12 = <u8 as From<bool>>::from(copy _2) "
                    "-> [return: bbNUM, unwind continue];")
    if checked:
        n, m, i = exact(b[i], '_13 = const NUM_i32 as u32 (IntToInt); _14 = Lt(move _13, const 8_u32); '
                       'assert(move _14, "attempt to shift left by ' + chr(96) + '{}'+ chr(96) +
                       ', which would overflow", const NUM_i32) -> [success: bbNUM, unwind continue];')
        check(n == m and int(n) < 8, "unsafe shift")
    order = "_15" if checked else "_13"
    shift, i = exact(b[i], "_11 = Shl(move _12, const NUM_i32); _8 = BitOr(move _9, move _11); "
                     f"{order} = std::sync::atomic::Ordering::Relaxed; "
                     f"_6 = Atomic::<u8>::store(move _7, move _8, move {order}) -> [return: bbNUM, unwind continue];")
    check(not checked or n == shift, "unchecked shift")
    exact(b[i], "return;")
    return f"def store (loaded : UInt8) (lld : Bool) : UInt8 := (loaded &&& ~~~({mask} : UInt8)) ||| ((if lld then (1 : UInt8) else 0) <<< ({shift} : UInt8))"


def metadata(mir):
    _, b = function(mir, "settle")
    i, = exact(b["0"], "_3 = Option::<String>::take(copy _1) -> [return: bbNUM, unwind continue];")
    some, empty, dead = exact(b[i], "_4 = discriminant(_3); switchInt(move _4) -> [1: bbNUM, 0: bbNUM, otherwise: bbNUM];")
    exact(b[dead], "unreachable;")
    i, = exact(b[some], "_5 = move ((_3 as Some).0: std::string::String); _9 = &_5; "
               "_8 = <String as Deref>::deref(copy _9) -> [return: bbNUM, unwind: bb14];")
    flag, i = exact(b[i], "_7 = parse_package_metadata(copy _8, const BOOL, copy _2) -> [return: bbNUM, unwind: bb14];")
    i, = exact(b[i], "_6 = <Result<Option<String>, anyhow::Error> as Try>::branch(move _7) -> [return: bbNUM, unwind: bb14];")
    ok, err = exact(b[i], "_10 = discriminant(_6); switchInt(move _10) -> [0: bbNUM, 1: bbNUM, otherwise: bb" + dead + "];")
    i, = exact(b[ok], "_12 = move ((_6 as Continue).0: std::option::Option<std::string::String>); "
               "drop((*_1)) -> [return: bbNUM, unwind: bb11];")
    exact(b[i], "(*_1) = copy _12; drop(_5) -> [return: bb" + empty + ", unwind continue];")
    ret, = exact(b[empty], "_0 = Result::<(), anyhow::Error>::Ok(const ()); goto -> bbNUM;")
    i, = exact(b[err], "_11 = move ((_6 as Break).0: std::result::Result<!, anyhow::Error>); "
               "_0 = <Result<(), anyhow::Error> as FromResidual<Result<!, anyhow::Error>>>::from_residual(copy _11) "
               "-> [return: bbNUM, unwind: bb14];")
    exact(b[i], "drop(_5) -> [return: bb" + ret + ", unwind continue];")
    exact(b[ret], "return;")
    return flag


def package(mir, meta):
    _, b = function(mir, "settle_package")
    i, = exact(b["0"], "_4 = &(((*_1).2: bald_args_state::CommonState<'_>).3: bald_args_output_mode::OutputMode); "
               "_3 = bald_args_output_mode::OutputMode::lld(move _4) -> [return: bbNUM, unwind continue];")
    gnu, done = exact(b[i], "switchInt(move _3) -> [0: bbNUM, otherwise: bbNUM];")
    i, = exact(b[gnu], "_7 = &mut ((((*_1).3: bald_args_state::ElfLayoutState).0: bald_args_elf::LayoutArgs).22: "
               "std::option::Option<std::string::String>); _6 = bald_args_package_metadata::settle(copy _7, copy _2) "
               "-> [return: bbNUM, unwind continue];")
    i, = exact(b[i], "_5 = <Result<(), anyhow::Error> as Try>::branch(move _6) -> [return: bbNUM, unwind continue];")
    err, dead = exact(b[i], "_8 = discriminant(_5); switchInt(move _8) -> [0: bb" + done + ", 1: bbNUM, otherwise: bbNUM];")
    exact(b[dead], "unreachable;")
    ret, = exact(b[done], "_0 = Result::<(), anyhow::Error>::Ok(const ()); goto -> bbNUM;")
    exact(b[err], "_9 = move ((_5 as Break).0: std::result::Result<!, anyhow::Error>); "
          "_0 = <Result<(), anyhow::Error> as FromResidual<Result<!, anyhow::Error>>>::from_residual(copy _9) "
          "-> [return: bb" + ret + ", unwind continue];")
    exact(b[ret], "return;")
    flag = metadata(meta)
    return """
def package (parse : Metadata) (s : State σ) (log : List Effect) : Exit σ :=
  match (bald_args_output_mode.OutputMode.lld s.common.mode).match with
  | .ok true => .continued log s
  | .ok false =>
    match s.elf_layout.args.package_metadata with
    | none => .continued log { s with elf_layout.args.package_metadata := none }
    | some text =>
      let (messages, result) := parse text FLAG
      let events := log ++ [.metadata text messages]
      match result with
      | .ok value => .continued events { s with elf_layout.args.package_metadata := value }
      | .error e => .failed events e
  | _ => .outside
""".replace("FLAG", flag)


# parse_options clears these flags before moving state into Continue.
STATE_FLAGS = range(1002, 1013)
# The return paths also clear flags for _11, before (_26) and _10.
TEST_FLAG = "(?:" + "|".join(f"_{k}" for k in (*STATE_FLAGS, 1013)) + ")"
CLEAR_FLAG = rf"(?:{TEST_FLAG}|_1021|_1024)"


def normal_return(b, start):
    """Follow every drop-flag alternative. No write to the returned value."""
    done = set()

    def visit(i, visiting):
        check(i not in visiting, "cycle on return")
        if i in done:
            return
        line = re.sub(rf"^(?:{CLEAR_FLAG} = const false; )+", "", b[i])
        if line != "return;":
            m = re.fullmatch(r"drop\(\(*_(?:21|25|11)\b[^;]*\) -> \[return: bb(\d+), unwind(?:: bb\d+| continue)\];"
                             rf"|switchInt\(copy {TEST_FLAG}\) -> \[0: bb(\d+), otherwise: bb(\d+)\];"
                             r"|goto -> bb(\d+);", line)
            check(m, f"non-drop effect after result: {line}")
            for j in m.groups():
                if j is not None:
                    visit(j, visiting | {i})
        done.add(i)

    visit(start, set())


def promoted(mir, index, ty):
    pat = rf"^const parse_options::promoted\[{index}\]: {ty} = \{{(.*?)^\}}"
    const, = re.findall(pat, mir, re.S | re.M)
    body = " ".join(const.split("bb0: {")[1].split())
    if ty == "&&str":
        exact(body, "_1 = const bald_args_diagnostics::IGNORED_SONAME; _0 = &_1; return; }")
        return
    m = re.fullmatch(r"_1 = bald_driver_options::Driver::(Gnu|Native); _0 = &_1; return; \}", body)
    check(m, f"unexpected driver {body}")
    return "." + m[1].lower()


def caller(mir):
    body, b = function(mir, "parse_options")
    for name, var in zip("diagnostics words driver lld state before front read empty_soname".split(),
                         (8, 13, 16, 20, 21, 26, 39, 44, 48)):
        check(body.count(f"debug {name} => _{var};") == 1, f"entry register for {name}")
    start, = [k for k, v in b.items() if " = start(" in v]
    i, = exact(b[start], "_45 = &mut _21; _1021 = const false; _46 = move _26; _47 = copy _39; "
               "_44 = start(copy _45, move _46, move _47) -> [return: bbNUM, unwind: bb965];")
    i, = exact(b[i], "_48 = copy (((_21.4: bald_args_state::ElfLinkState).6: bald_args_exports::Reports).20: bool); "
               "_51 = &mut _21; _50 = settle_front(copy _8, copy _51) -> [return: bbNUM, unwind: bb965];")

    def propagate(i, result, discr, moved):
        reg = result - 1
        i, = exact(b[i], f"_{reg} = <Result<(), anyhow::Error> as Try>::branch(move _{result}) "
                   "-> [return: bbNUM, unwind: bb965];")
        ok, err, impossible = exact(b[i], f"_{discr} = discriminant(_{reg}); switchInt(move _{discr}) "
                                    "-> [0: bbNUM, 1: bbNUM, otherwise: bbNUM];")
        exact(b[impossible], "unreachable;")
        exit_, = exact(b[err], f"_{moved} = move ((_{reg} as Break).0: std::result::Result<!, anyhow::Error>); "
                       "_0 = <Result<ControlFlow<Reply, ParseState<'_>>, anyhow::Error> as "
                       f"FromResidual<Result<!, anyhow::Error>>>::from_residual(copy _{moved}) "
                       "-> [return: bbNUM, unwind: bb965];")
        normal_return(b, exit_)
        return ok

    def prefix(i, reg):
        out, = exact(b[i], f"_{reg+1} = RangeTo::<usize> {{ end: copy _44 }}; _{reg} = "
                     f"<[&str] as Index<RangeTo<usize>>>::index(copy _13, move _{reg+1}) "
                     "-> [return: bbNUM, unwind: bb965];")
        return out

    i = prefix(propagate(i, 50, 52, 53), 55)
    i, = exact(b[i], "_57 = &mut ((_21.2: bald_args_state::CommonState<'_>).4: u64); "
               "_54 = note_directories(copy _55, copy _57) -> [return: bbNUM, unwind: bb965];")
    i = prefix(i, 59)
    i, = exact(b[i], "_61 = &mut (_21.0: bald_args_common::IgnoredArgs<'_>); "
               "_58 = note_ignored(copy _59, copy _61) -> [return: bbNUM, unwind: bb965];")
    i, = exact(b[i], "_62 = Diagnostics::set_lld(copy _8, copy _20) -> [return: bbNUM, unwind: bb965];")
    cross, i = exact(b[i], "_64 = &_16; _65 = const parse_options::promoted[NUM]; "
                     "_63 = <Driver as PartialEq>::eq(move _64, move _65) -> [return: bbNUM, unwind: bb965];")
    fast, i = exact(b[i], "((_21.2: bald_args_state::CommonState<'_>).12: bool) = move _63; "
                    "_67 = &_16; _68 = const parse_options::promoted[NUM]; "
                    "_66 = <Driver as PartialEq>::eq(move _67, move _68) -> [return: bbNUM, unwind: bb965];")
    slow, i = exact(b[i], "switchInt(move _66) -> [0: bbNUM, otherwise: bbNUM];")
    exact(b[slow], "_92 = std::ops::RangeFrom::<usize> { start: copy _44 }; "
          "_91 = <[&str] as Index<std::ops::RangeFrom<usize>>>::index(copy _13, move _92) "
          "-> [return: bbNUM, unwind: bb965];")
    i, = exact(b[i], "_70 = PtrMetadata(copy _13); _69 = Eq(copy _44, move _70); "
               f"switchInt(move _69) -> [0: bb{slow}, otherwise: bbNUM];")
    i, = exact(b[i], "_72 = &(((_21.2: bald_args_state::CommonState<'_>).16: bald_args_gnu_defaults::Information).1: "
               "std::option::Option<std::string::String>); _71 = Option::<String>::is_none(move _72) "
               "-> [return: bbNUM, unwind: bb965];")
    i, = exact(b[i], f"switchInt(move _71) -> [0: bb{slow}, otherwise: bbNUM];")
    final, i = exact(b[i], "_73 = copy _48; switchInt(move _73) -> [0: bbNUM, otherwise: bbNUM];")
    message, i = exact(b[i], "_77 = const parse_options::promoted[NUM]; _76 = (move _77,); "
                       "_975 = no_retag copy (_76.0: &&str); "
                       "_79 = core::fmt::rt::Argument::<'_>::new_display::<&str>(copy _975) -> [return: bbNUM, unwind: bb965];")
    promoted(mir, message, "&&str")
    i, = exact(b[i], r'_78 = [move _79]; _80 = const b"\xc0\x00"; _81 = &_78; '
               "_75 = Arguments::<'_>::new::<2, 1>(move _80, copy _81) -> [return: bbNUM, unwind: bb965];")
    i, = exact(b[i], "_74 = Diagnostics::warn(copy _8, move _75) -> [return: bbNUM, unwind: bb965];")
    exact(b[i], f"goto -> bb{final};")
    i, = exact(b[final], "_84 = &mut _21; _83 = settle_package(copy _84, copy _8) -> [return: bbNUM, unwind: bb965];")
    i = propagate(i, 83, 85, 86)
    flags = "".join(f"_{k} = const false; " for k in STATE_FLAGS)
    ret, = exact(b[i], flags + "_88 = move _21; _87 = ControlFlow::<Reply, ParseState<'_>>::Continue(move _88); "
                 "_0 = Result::<ControlFlow<Reply, ParseState<'_>>, anyhow::Error>::Ok(move _87); goto -> bbNUM;")
    normal_return(b, ret)
    return """
def afterRead (settle : State σ → Option (List Bool × Except String (State σ)))
    (ops : Ops) (driver : Grammar) (lld : Bool) (loaded : UInt8)
    (words : List String) (read : Nat) (s : State σ) : Exit σ :=
  let nameless := s.elf_link.reports.nameless
  match settle s with
  | none => .outside
  | some (kept, .error e) => .failed [.keepNames kept] e
  | some (kept, .ok t) =>
    if read ≤ words.length then
      let slice := words.take read
      let d := dirs slice
      let r := ignored slice
      let u := { t with
        common.aux_hash := d.foldl ops.hash t.common.aux_hash
        relink_ignored_args := r.foldl ops.push t.relink_ignored_args
        common.cross_driver_options := driver == CROSS }
      let log := [Effect.keepNames kept, .directories d, .ignoredArgs r, .style loaded (store loaded lld)]
      if driver == FAST && read == words.length && u.common.information.output_format.isNone then
        package ops.parse u (if nameless then log ++ [.ignoredSoname] else log)
      else .slow log u
    else .badIndex [.keepNames kept]
""".replace("CROSS", promoted(mir, cross, "&Driver")).replace("FAST", promoted(mir, fast, "&Driver"))


HEADER = """
namespace DriverParsedState
open Aeneas Aeneas.Std bald_args

abbrev State (σ : Type) [Foreign σ] := bald_args_state.ParseState (σ := σ)
variable {σ : Type} [Foreign σ]

inductive Grammar where
  | gnu | native | other
  deriving BEq

inductive Effect where
  | keepNames (fatal : List Bool)
  | directories (paths : List String)
  | ignoredArgs (args : List String)
  | style (loaded stored : UInt8)
  | ignoredSoname
  | metadata (text : String) (messages : List String)
  deriving DecidableEq

inductive Exit (σ : Type) [Foreign σ] where
  | continued (log : List Effect) (s : State σ)
  | failed (log : List Effect) (error : String)
  | slow (log : List Effect) (s : State σ)
  | badIndex (log : List Effect)
  | outside

abbrev Metadata := String → Bool → List String × Except String (Option String)
structure Ops where
  hash : Std.U64 → String → Std.U64
  push : bald_args_common.IgnoredArgs → String → bald_args_common.IgnoredArgs
  parse : Metadata
"""


CRATES = ("parser", "parse-a", "plain", "pe-gnu", "script-files", "package-metadata", "diagnostics")
LEAN = ["lean", "-DwarningAsError=true"]


def generate(mirs, checked):
    return "\n".join(["import Args", "import DriverParsedStateNotes",
                      front.extract(mirs["parse-a"], mirs["plain"], checked), HEADER,
                      style(mirs["diagnostics"], checked),
                      package(mirs["parser"], mirs["package-metadata"]), caller(mirs["parser"]),
                      "end DriverParsedState\n"])


def controls(mirs, checked):
    front.controls(mirs["parse-a"], mirs["plain"], checked)
    notes.controls(mirs["script-files"], mirs["pe-gnu"], checked)
    for key, old, new in [
        ("parser", "_1021 = const false;\n        _46 = move _26;", "_1021 = const true;\n        _46 = move _26;"),
        ("parser", "start(copy _45, move _46, move _47) -> [return: bb20, unwind: bb965]",
         "start(copy _45, move _46, move _47) -> [return: bb20, unwind: bb964]"),
        ("parser", "switchInt(copy _1002) -> [0: bb935", "switchInt(copy _1001) -> [0: bb935"),
        ("parser", "Diagnostics::set_lld(copy _8, copy _20)", "Diagnostics::set_lld(copy _8, const true)"),
        ("parser", "Eq(copy _44, move _70)", "Ne(copy _44, move _70)"),
        ("parser", "move _71) -> [0: bb45, otherwise: bb36", "move _71) -> [0: bb36, otherwise: bb45"),
        ("parser", "note_ignored(copy _59, copy _61)", "note_ignored(copy _13, copy _61)"),
        ("parser", "_73 = copy _48;", "_73 = const false;"),
        ("parser", "from_residual(copy _86)", "from_residual(copy _53)"),
        ("parser", "_88 = move _21;", "_88 = move _26;"),
        ("package-metadata", "(*_1) = copy _12;\n        drop(_5)", "(*_1) = Option::<String>::None;\n        drop(_5)"),
    ]:
        src = mirs[key]
        check(src.count(old) == 1, f"ambiguous {old}")
        try:
            generate({**mirs, key: src.replace(old, new)}, checked)
        except ValueError:
            print("rejected", old)
        else:
            raise ValueError(f"accepted {new}")


def compile_module(work, module, audits=0, reject=None):
    name = module + ".lean"
    src = work / name
    if not src.exists():
        src.write_bytes((ROOT / "verification/aeneas" / name).read_bytes())
    output = [] if reject else ["-o", module + ".olean"]
    run = subprocess.run([*LEAN, *output, src], cwd=work, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    if reject:
        check(run.returncode == 1 and name + ":" in run.stdout and "error:" in run.stdout
              and reject in run.stdout,
              f"expected Lean rejection: {run.stdout}")
        return
    print(run.stdout, flush=True)
    run.check_returncode()
    reports = re.findall(r"depends on axioms: \[(.*?)\]|does not depend on any axioms", run.stdout, re.S)
    check(len(reports) == audits and all(not ax or set(re.split(r",\s*", ax)) <=
          {"propext", "Classical.choice", "Quot.sound"} for ax in reports), f"unexpected {module} audit")


def verify(work, root, libs, checked, mirs):
    mode = "checked" if checked else "unchecked"
    print(mode, flush=True)
    dirs = list((root / mode).glob("*/clean"))
    check(root / mode / "args/clean" in dirs, "expected clean ELF args build")
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [work, *dirs, root / "modules", root / "reference", libs]))
    (work / "DriverParsedStateNotesMir.lean").write_text(
        notes.extract(mirs["script-files"], mirs["pe-gnu"], checked))
    compile_module(work, "DriverParsedStateNotesMir")
    compile_module(work, "DriverParsedStateNotes", 1)
    controls(mirs, checked)
    generated = work / "DriverParsedStateMir.lean"
    generated.write_text(generate(mirs, checked))
    compile_module(work, "DriverParsedStateMir")
    (work / "DriverGnuDomain.lean").write_bytes((ROOT / "verification/DriverGnuDomain.lean").read_bytes())
    compile_module(work, "DriverGnuDomain", 4)
    compile_module(work, "DriverParsedState", 8)
    compile_module(work, "CommandCases")
    compile_module(work, "DriverParsedStateControls")
    compile_module(work, "DriverParsedStateCommand", 3)
    compile_module(work, "DriverParsedStatePrefix", 1)
    compile_module(work, "DriverParsedStateDirect", 3)
    # These MIR changes remain well-formed. They must break the Lean result.
    for key, old, new, symptom in [
        ("diagnostics", "_10 = Not(const 2_u8)", "_10 = Not(const 1_u8)", "loaded &&& 254 = loaded &&& 253"),
        ("parser", "_65 = const parse_options::promoted[29]", "_65 = const parse_options::promoted[28]",
         "cross_driver_options := true"),
    ]:
        check(mirs[key].count(old) == 1, "mutation absent")
        generated.write_text(generate({**mirs, key: mirs[key].replace(old, new)}, checked))
        compile_module(work, "DriverParsedStateMir")
        compile_module(work, "DriverParsedState", reject=symptom)
        print("Lean rejected", new, flush=True)


def run(root, fork):
    os.chdir(ROOT)
    os.environ.pop("BALD_MIR_DIR", None)
    os.environ.pop("LEAN_PATH", None)
    lean = fork / "backends/lean"
    subprocess.run([ROOT / "scripts/check-lean-version.sh", lean / "lean-toolchain"], check=True)
    subprocess.run(["rustc", "--version"], check=True)
    libs = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=lean, text=True).strip()
    layouts()
    for checked in (True, False):
        flag = str(checked).lower()
        os.environ.update(CARGO_PROFILE_DEV_OVERFLOW_CHECKS=flag, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=flag)
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            mirs = {}
            for name in CRATES:
                path = work / (name + ".mir")
                emit_mir("bald-args-" + name, path)
                mirs[name] = path.read_text()
            verify(work, root, libs, checked, mirs)


if __name__ == "__main__":
    run(*(Path(x).resolve() for x in sys.argv[1:]))
