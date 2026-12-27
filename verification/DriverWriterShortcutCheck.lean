import DriverWriterShortcutMir

/-! From the repository root, with the compiled module on LEAN_PATH:
    python3 verification/proof_mir.py bald-output /tmp/output.mir
    lean -DwarningAsError=true --run verification/DriverWriterShortcutCheck.lean /tmp/output.mir
Repeat with the pinned nightly and both overflow/debug settings in separate
builds. This is the external compiler-text check, not a Lean axiom. It pins
all instructions of every block interpreted by walk (including both cuts).
The post-join continuation and panic cleanup are outside that interpretation. -/
open LinkReference.Equivalence.DriverProductionObserve.WriterShortcut

private def header := "fn write_parallel::{closure#10}(_1: &{closure@crates/bald-output/src/lib.rs:317:26: 317:67}, _2: &Par, _3: &mut [u8]) -> (Result<(), anyhow::Error>, Result<bald_output_plt::RelAddends, anyhow::Error>) {\n    debug par => _2;\n    debug content => _3;\n    debug layout => (*((*_1).0: &bald_layout_types::Layout<'_>));\n    debug content_side => (*((*_1).1: &{closure@crates/bald-output/src/lib.rs:276:24: 276:69}));\n    debug serial => (*((*_1).2: &bool));\n    debug dyn_side => (*((*_1).3: &{closure@crates/bald-output/src/lib.rs:243:20: 243:65}));\n    debug eh_side => (*((*_1).4: &{closure@crates/bald-output/src/lib.rs:273:19: 273:64}));"

private def capture := "        _98 = {closure@crates/bald-output/src/lib.rs:276:24: 276:69} { image_edits__record_a53: move _99, layout: copy _10, reuse: move _100, cache: move _101, files: copy _8, resolution: copy _9, apply_dynamic_relocs: move _102, report_errors: move _103, content_plan__jobs: copy _168, content_plan__spans: copy _169, content_plan__covers_code: move _104, content_plan__job_gaps: copy _170, content_plan__debug_blobs: copy _171, mode__reused: move _105, mode__prepared_covers_output: move _106, mode__retained_merge_bytes: move _107, mode__streaming: move _108, compare_reused: move _109, early_digest: move _110, boundary_chunk: move _111, early_partials: move _112, early_digest_discard: move _113, pages: move _114 };\n        _116 = &_98;\n        _117 = &_18;\n        _118 = &_90;\n        _119 = &_95;\n        _115 = {closure@crates/bald-output/src/lib.rs:317:26: 317:67} { layout: copy _10, content_side: move _116, serial: move _117, dyn_side: move _118, eh_side: move _119 };"

private def body (mir name : String) : Option String := do
  let [_, tail] := mir.splitOn ("\nfn " ++ name ++ "(") | none
  let text :: _ :: _ := tail.splitOn "\n}" | none
  return "fn " ++ name ++ "(" ++ text

private def block (i : Nat) (n : Node) :=
  "    bb" ++ toString i ++ ": {\n" ++
    String.join (n.lines.map fun l => "        " ++ l ++ "\n") ++ "    }"

private def valid (mir : String) : Bool := Id.run do
  let some outer := body mir "write_parallel" | return false
  let some inner := body mir "write_parallel::{closure#10}" | return false
  unless outer.contains capture && outer.contains "debug content_side => _98;" &&
      outer.contains "debug write_sections => _115;" && outer.contains "debug layout => _10;" &&
      outer.contains "debug serial => _18;" &&
      outer.contains "_19 = current_num_threads() -> [return: bb1, unwind continue];" &&
      outer.contains "_18 = Eq(move _19, const 1_usize);" &&
      inner.startsWith (header ++ "\n") do return false
  let [_, rest] := inner.splitOn "\n    bb0: {" | return false
  let mut expected := ""
  for i in [:18] do
    let some n := code i | return false
    expected := expected ++ block i n ++ "\n\n"
  let some ret := code 20 | return false
  return ("    bb0: {" ++ rest).startsWith (expected ++ "    bb18: {") &&
    inner.contains ("\n" ++ block 20 ret ++ "\n")

/-- MIR prints ordinals. Reject unknown declarations in these structs,
including cfg attributes that might change the numbering. -/
private def fields (src name : String) : Option (List String) := do
  let [_, rest] := src.splitOn ("pub struct " ++ name ++ " {\n") | none
  let decl :: _ :: _ := rest.splitOn "\n}" | none
  let lines := (decl.splitOn "\n").filter fun l => !(l.startsWith "    ///")
  guard (lines.all fun l => l.startsWith "    pub " && l.endsWith ",")
  return lines

private def projections (src : String) : Bool := Id.run do
  let some l := fields src "Layout<'link>" | return false
  let some d := fields src "DynamicState" | return false
  let some s := fields src "SyntheticLayout" | return false
  return l[3]? == some "    pub synthetic: SyntheticLayout," &&
    l[4]? == some "    pub dynamic: DynamicState," &&
    d[0]? == some "    pub info: Option<Box<DynInfo>>," &&
    s[16]? == some "    pub ifunc_sections: Option<IfuncSections>," &&
    s[11]? == some "    pub interp_phdr: Option<OutputSectionId>," &&
    s[9]? == some "    pub eh_sec: Option<OutputSectionId>,"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected bald-output MIR path")
  let mir ← IO.FS.readFile file
  let src ← IO.FS.readFile "crates/bald-layout-types/src/lib.rs"
  unless projections src do throw (IO.userError "layout projections changed")
  unless valid mir do throw (IO.userError "write_sections MIR mismatch")
  if projections (src.replace "pub interp_phdr:" "pub other:") then
    throw (IO.userError "accepted changed projection")
  for (a,b) in [
      ("content_side: move _116", "content_side: move _118"),
      (".11: std::option::Option", ".9: std::option::Option"),
      ("0: bb9, otherwise: bb13", "0: bb13, otherwise: bb9"),
      ("0: bb15, otherwise: bb14", "0: bb14, otherwise: bb15"),
      ("call(copy _48, move _14)", "call(copy _51, move _14)"),
      ("_18 = <bald_output_plt::RelAddends as Default>::default()", "_18 = move _20"),
      ("_0 = (move _13, move _17)", "_0 = (move _19, move _17)")] do
    if valid (mir.replace a b) then throw (IO.userError ("accepted mutation of " ++ a))
  IO.println "write_sections MIR, captures, fields and eight rejection controls passed"
