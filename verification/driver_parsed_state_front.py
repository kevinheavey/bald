"""Lower the normal MIR edges of settle_front for driver_parsed_state.

Pin every normal block, including erased instructions, as in driver_drain_extract.
Project keep_names as an event (its result is dead with fatal_warnings off).
Reject out-of-scope diagnostic effects before interpreting this slice. Nonempty
export iteration and short-address installation are separate fallible calls.
"""
import hashlib
import re

from proof_mir import ROOT, check


PINS = {
    "settle_front": "ef739282b642975382cd762cf276b9ae1bf740388facea0ec9a32fee9eae0221",
    "settle_reports": "0de03621bf7b0165fb140c704c06c1038072b7587c9014ff6046a3d928b0a3c9",
    "settle::settle": "399e9e9f4adcce81ae354376db9d6e4d6c606c6a01e14cf1f46d222a2fb4d69f",
}


def blocks(mir, name, signature):
    bodies = re.findall(r"^fn " + re.escape(name) + r"\(.*?^\}", mir, re.M | re.S)
    check(len(bodies) == 1 and bodies[0].startswith(f"fn {name}{signature} {{\n"), name)
    pairs = re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", bodies[0], re.M | re.S)
    code = {int(i): " ".join(c.split()) for i, c in pairs}
    digest = hashlib.sha256("\n".join(f"{i} {x}" for i, x in code.items()).encode()).hexdigest()
    check(len(code) == len(pairs) and digest == PINS[name], f"{name} MIR drift: {digest}")
    return code


def successor(c):
    n, = re.findall(r"(?:return: |success: |goto -> )bb(\d+)", c)
    return int(n)


def arm(c, label):
    n, = re.findall(rf"(?:\[|, ){label}: bb(\d+)", c)
    return int(n)


def fields(crate, struct):
    # MIR uses declaration order even when the memory layout reorders fields.
    src = (ROOT / f"crates/bald-{crate}/src/lib.rs").read_text()
    body, = re.findall(r"^pub struct " + struct + r"\b[^\n]* \{\n(.*?)^\}", src, re.M | re.S)
    return re.findall(r"^    (?:pub )?(\w+): ", body, re.M)


def taken_reports():
    # mem::take gets its replacement from the derived Default instance.
    src = (ROOT / "crates/bald-args-exports/src/lib.rs").read_text()
    body, = re.findall(r"^#\[derive\(Default\)\]\npub struct Reports \{\n(.*?)^\}", src, re.M | re.S)
    defaults = {"Option<bool>": "none", "bool": "false", "Vec<bool>": "alloc.vec.Vec.new _"}
    types = re.findall(r"^    pub (\w+): (.*),$", body, re.M)
    check(types[0] == ("traced", "Vec<String>") and len(types) == 22, "report default")
    return "⟨traced," + ",".join(defaults[t] for _, t in types[1:]) + "⟩"


def lower_reports(a, requests):
    code = blocks(a, "settle_reports", "(_1: Reports, _2: &mut DiagnosticsArgs) -> ()")
    names = fields("args-elf", "DiagnosticsArgs")
    writes = {}
    i = 0
    while "drop(_1)" not in code[i]:
        c = code[i]
        # Translate the two inline |= operations as well as unwrap_or and or.
        for src, dst in re.findall(r"copy \(_1\.(\d+): bool\); \(\(\*_2\)\.(\d+): bool\) = BitOr", c):
            name = names[int(dst)]
            writes[name] = f"d.{name} || a.{requests[int(src)]}"
        src, = re.findall(r"copy \(_1\.(\d+): std::option::Option<bool>\)", c)
        old, = re.findall(r"copy \(\(\*_2\)\.(\d+): [^)]*\); _\d+ = Option", c)
        i = successor(c)
        dst, = re.findall(r"^\(\(\*_2\)\.(\d+): [^)]*\) = move", code[i])
        check(old == dst, "report fallback must use the previous field")
        name, asked = names[int(dst)], requests[int(src)]
        writes[name] = (f"a.{asked}.getD d.{name}" if "::unwrap_or(" in c else
                        f"match a.{asked} with | none => d.{name} | some x => some x")
    check(len(writes) == 12 and code[successor(code[i])] == "return;", "report writes")
    return "\n".join(f"    {k} := {v}" for k, v in writes.items())


def empty_exports(plain):
    code = blocks(plain, "settle::settle",
                  "(_1: I, _2: &mut F, _3: &mut ElfDynamicState, _4: &mut Vec<(usize, bool)>) "
                  "-> Result<Option<String>, <F as Files>::Error>")
    # Vec::iter on the empty taken vector. The first next returns None.
    init, = re.findall(r"_5 = Option::<String>::(\w+);", code[0])
    step = successor(code[successor(code[0])])
    check("::next(copy _10)" in code[step], "exports iterator")
    drop = arm(code[successor(code[step])], 0)
    end = code[successor(code[drop])]
    check("_50 = move _5; _0 = Result::<Option<String>, <F as Files>::Error>::Ok(move _50);" in end
          and code[successor(end)] == "return;", "empty export result")
    return {"None": "none"}[init]


def lower_front(code, requests):
    # Follow precisely the quiet path. Unsupported side effects do not imply
    # success. The PE write (opaque PE type) is x |= false on this path.
    guards = []
    i = 0
    while " = settle_reports(" not in code[i]:
        c = code[i]
        if "switchInt" not in c:
            i = successor(c)
            continue
        if "_3." in c:
            index, = re.findall(r"\(_3\.(\d+): ", c)
            guards.append("a." + requests[int(index)] + (".isSome" if "discriminant" in c else ""))
        else:
            index, = re.findall(r"\.(\d+): bool", c)
            guards.append("s.common.args." + fields("args-common", "CommonArgs")[int(index)])
        i = arm(c, 0)
    suffix, = re.findall(r"copy \(_3\.(\d+): bool\)", code[i])
    guards.append("a." + requests[int(suffix)])
    check(len(guards) == 9 and "std::mem::take::<Reports>" in code[0] and
          "Diagnostics::keep_names(copy _1, copy _26)" in code[13], "front events")
    # Extract the order of the array consumed by the section loop.
    setup = code[successor(code[successor(code[i])])]
    tags = dict(re.findall(r"(_\d+) = bald_layout_control::ShortSection::(\w+);", setup))
    order, = re.findall(r"_56 = \[(.*?)\];", setup)
    layout = (ROOT / "crates/bald-layout-control/src/lib.rs").read_text()
    variants, = re.findall(r"^pub enum ShortSection \{\n(.*?)^\}", layout, re.M | re.S)
    values = {name: i for i, name in enumerate(re.findall(r"^    (\w+),$", variants, re.M))}
    check(len(values) == 3, "section discriminants")
    sections = [values[tags[var]] for var in re.findall(r"move (_\d+)", order)]
    step = successor(code[successor(setup)])
    switch = code[successor(code[step])]
    lookup = code[successor(code[arm(switch, 1)])]
    install = code[arm(lookup, 1)]
    branch = code[successor(code[successor(code[successor(install)])])]
    check(arm(lookup, 0) == arm(branch, 0) == step and "set_short_section_start" in install,
          "section backedge")
    handoff = successor(code[arm(switch, 0)])
    check("std::mem::take::<Vec<Export>>" in code[handoff], "export handoff")
    while "bald_args_plain::settle::settle" not in code[handoff]:
        handoff = successor(code[handoff])
    result = code[successor(code[successor(code[handoff])])]
    for test in [branch, result]:
        error = code[arm(test, 1)]
        check("::from_residual" in error and successor(code[successor(error)]) == 64, "error return")
    output = code[arm(result, 0)]
    update = code[arm(output, 1)]
    check("Option::<bald_args_elf_formats::RawFormat>::None" in update and
          successor(code[successor(update)]) == arm(output, 0) and
          "Result::<(), anyhow::Error>::Ok" in code[arm(output, 0)], "output format return")
    return " ||\n      ".join(guards), sections


def extract(a, plain, checked):
    code = blocks(a, "settle_front", "(_1: &Diagnostics, _2: &mut ParseState<'_>) -> Result<(), anyhow::Error>")
    requests = fields("args-exports", "Reports")
    guards, order = lower_front(code, requests)
    empty = empty_exports(plain)
    # Ensure the pinned MIR field numbers and the names in the Args extraction
    # agree even for field swaps that would leave the printed types identical.
    for crate, name, places in [
        ("args-state", "ParseState", {1: "input", 2: "common", 3: "elf_layout", 4: "elf_link", 5: "elf_dynamic",
                                     6: "diagnostics", 8: "script", 9: "pe", 14: "optimization"}),
        ("args-state", "CommonState", {0: "args", 3: "mode", 4: "aux_hash", 16: "information"}),
        ("args-state", "ElfLinkState", {6: "reports"}),
        ("args-state", "ElfDynamicState", {3: "exports"}),
        ("args-state", "ElfLayoutState", {0: "args"}),
        ("args-state", "InputState", {2: "lib_dirs"}),
        ("args-state", "ScriptState", {10: "input_format_events"}),
        ("args-state", "OptimizationState", {0: "args"}),
        ("args-state", "DiagnosticsState", {0: "args"}),
        ("args-pe", "PeArgs", {0: "force_exe_suffix"}),
        ("args-elf", "OptimizationArgs", {25: "oformat", 26: "oformat_explicit"}),
        ("args-elf", "LayoutArgs", {36: "control"}),
        ("args-common", "CommonArgs", {26: "aux_files", 37: "chroot"}),
        ("args-gnu-defaults", "Information", {1: "output_format"}),
        ("layout-control", "LayoutControl", {16: "short_segment_starts"}),
        ("args-exports", "Reports", {0: "traced", 21: "kept_names"}),
    ]:
        actual = fields(crate, name)
        check(all(actual[i] == field for i, field in places.items()), f"{name} field drift")
    return f"""
namespace DriverParsedState
open Aeneas Aeneas.Std bald_args

def reports (traced : alloc.vec.Vec String) : bald_args_exports.Reports :=
  {taken_reports()}

def settleReports (a : bald_args_exports.Reports) (d : bald_args_elf.DiagnosticsArgs) :=
  {{ d with
{lower_reports(a, requests)} }}

structure FrontCalls (σ : Type) [Foreign σ] where
  short : Nat → Std.U64 → Bool → bald_args_state.ElfLayoutState (σ := σ) →
    Option (Except String (bald_args_state.ElfLayoutState (σ := σ)))
  exports : alloc.vec.Vec bald_args_exports.Export → bald_args_state.ParseState (σ := σ) →
    Option (Except String (Option String × bald_args_state.ParseState (σ := σ)))

variable {{σ : Type}} [Foreign σ]

def sections (calls : FrontCalls σ) (s : bald_args_state.ParseState (σ := σ)) :
    List Nat → Option (Except String (bald_args_state.ParseState (σ := σ)))
  | [] => some (.ok s)
  | i :: tail =>
    match s.elf_layout.args.control.short_segment_starts.val[i]? with
    | none => none
    | some none => sections calls s tail
    | some (some addr) =>
      match (bald_args_output_mode.OutputMode.lld s.common.mode).match with
      | .ok lld => do
        match ← calls.short i addr lld s.elf_layout with
        | .error e => return .error e
        | .ok layout => sections calls {{ s with elf_layout := layout }} tail
      | _ => none

def finishFront (calls : FrontCalls σ) (s : bald_args_state.ParseState (σ := σ)) :
    Option (Except String (bald_args_state.ParseState (σ := σ))) := do
  let xs := s.elf_dynamic.exports
  let taken := {{ s with elf_dynamic.exports := alloc.vec.Vec.new _ }}
  let result : Except String (Option String × bald_args_state.ParseState (σ := σ)) ← match xs.val with
    | [] => some (.ok ({empty},taken))
    | _ => calls.exports xs taken
  match result with
  | .error e => return .error e
  | .ok pair =>
      let updated := pair.2
      let after := {{ taken with
        common.args.aux_files := updated.common.args.aux_files
        common.aux_hash := updated.common.aux_hash
        elf_dynamic := updated.elf_dynamic
        script.input_format_events := updated.script.input_format_events }}
      match pair.1 with
      | none => return .ok after
      | some text => return .ok {{ after with
          optimization.args.oformat := none
          optimization.args.oformat_explicit := true
          common.information.output_format := some text }}

def frontWith (calls : FrontCalls σ) (s : bald_args_state.ParseState (σ := σ)) :
    Option (List Bool × Except String (bald_args_state.ParseState (σ := σ))) := do
  let a := s.elf_link.reports
  if {guards} then none
  else
    let t := {{ s with
      elf_link.reports := reports a.traced
      diagnostics.args := settleReports {{ a with traced := alloc.vec.Vec.new _ }} s.diagnostics.args }}
    match ← sections calls t {order} with
    | .error e => return (a.kept_names.val,.error e)
    | .ok u => return (a.kept_names.val,← finishFront calls u)

end DriverParsedState
"""


def controls(a, plain, checked):
    for old, new in [
        ("_3 = std::mem::take::<Reports>(copy _4)", "_3 = move (*_4)"),
        ("Diagnostics::keep_names(copy _1, copy _26)", "Diagnostics::silenced(copy _1)"),
        ("_57 = bald_layout_control::ShortSection::Text", "_57 = bald_layout_control::ShortSection::Data"),
        ("_0 = Result::<(), anyhow::Error>::Ok(const ());\n        drop(_81)", "drop(_81)"),
        ("_7 = copy (_1.2: std::option::Option<bool>);\n        _8 = copy ((*_2).0: bool)",
         "_7 = copy (_1.1: std::option::Option<bool>);\n        _8 = copy ((*_2).0: bool)"),
        ("_5 = Option::<String>::None;\n        _6 = <I as IntoIterator>", "_5 = move _1;\n        _6 = <I as IntoIterator>"),
    ]:
        check(a.count(old) + plain.count(old) == 1, f"expected one mutation site: {old}")
        try:
            extract(a.replace(old, new), plain.replace(old, new), checked)
        except ValueError as exc:
            check("MIR drift" in str(exc), str(exc))
            print("rejected front mutation", old.split(";")[0])
        else:
            raise ValueError(f"accepted front mutation: {old}")
