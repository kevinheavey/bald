import DriverEmptyUnwindFrame

/-! Run with --run DriverEmptyUnwindCheck.lean true|false PATH.mir
from the repository root. Check the blocks used by attach, including
settle(None), and the ordinal of the size field. -/
open LinkReference.Equivalence.DriverEmptyUnwind

private def lines (op : Op) (z o : Nat) : List String :=
  let b := "bb" ++ toString z
  let branch := fun x => "switchInt(" ++ x ++ ") -> [0: " ++ b ++ ", otherwise: bb" ++ toString o ++ "];"
  let jump := "goto -> " ++ b ++ ";"
  match op with
  | .settle => ["_7 = settle(copy _2, copy _6) -> [return: " ++ b ++ ", unwind continue];"]
  | .header => [branch "copy _3"]
  | .clear => ["_8 = const false;",jump]
  | .size => ["_15 = copy ((*_2).3: u64);","_14 = Eq(move _15, const 0_u64);",branch "move _14"]
  | .emptyHeader => ["_16 = copy _8;",branch "move _16"]
  | .pair => ["_17 = Option::<OutputSectionId>::None;","_18 = Option::<OutputSectionId>::None;",
      "_0 = (move _17, move _18);",jump]
  | .ret => ["return;"]

private def block (body : String) (pc : Nat) (expected : List String) : Bool :=
  let tag := "\n    bb" ++ toString pc ++ ": {\n"
  match body.splitOn tag with
  | [_,rest] => rest.startsWith (String.join (expected.map ("        " ++ · ++ "\n")) ++ "    }\n")
  | _ => false

private def body (mir name : String) : Option String := do
  let [_,tail] := mir.splitOn ("\nfn " ++ name ++ "(") | none
  let text :: _ :: _ := tail.splitOn "\n}" | none
  return text ++ "\n"

private def valid (checked : Bool) (mir : String) : Bool := Id.run do
  let some settle := body mir "settle" | return false
  unless settle.startsWith "_1: &mut EhFrames, _2: Option<usize>) -> () {\n" &&
    block settle 0 ["_3 = discriminant(_2);","switchInt(move _3) -> [1: bb1, 0: bb9, otherwise: bb11];"] &&
    block settle 9 ["_0 = const ();","goto -> bb10;"] && block settle 10 ["return;"] do return false
  let some f := body mir "attach_eh_frame" | return false
  unless f.startsWith ("_1: &mut OutSecs, _2: &mut EhFrames, _3: bool, _4: bool, _5: &Resolution<'_>, " ++
    "_6: Option<usize>) -> (Option<OutputSectionId>, Option<OutputSectionId>) {\n" ++
    "    debug outsecs => _1;\n    debug eh => _2;\n    debug hdr => _3;\n    debug lld => _4;\n" ++
    "    debug resolution => _5;\n    debug count => _6;\n") do return false
  let last := if checked then 37 else 36
  for pc in [:last+1] do
    if let some (op,z,o) := code last pc then
      unless block f pc (lines op z o) do return false
  return true

private def sizeField (src : String) : Bool := Id.run do
  let [_,tail] := src.splitOn "pub struct EhFrames {\n" | return false
  let fields := (tail.splitOn "\n").filter fun l => !(l.startsWith "    ///")
  return fields[3]? == some "    pub size: u64,"

def main (args : List String) : IO Unit := do
  let [profile,file] := args | throw (IO.userError "expected profile and MIR file")
  unless ["true","false"].contains profile do throw (IO.userError "unknown profile")
  let check := valid (profile == "true")
  let mir ← IO.FS.readFile file
  let src ← IO.FS.readFile "crates/bald-layout-script-types/src/lib.rs"
  unless check mir && sizeField src do throw (IO.userError "attachment path changed")
  if sizeField (src.replace "pub size:" "pub other:") then throw (IO.userError "size ordinal")
  for key in ["0: bb9, otherwise: bb11","copy _2, copy _6","copy _3) -> [0: bb8",
      "_15 = copy ((*_2).3","0: bb12, otherwise: bb10","_16 = copy _8","_17 = Option::<OutputSectionId>::None"] do
    if check (mir.replace key "changed") then throw (IO.userError ("accepted mutation " ++ key))
  IO.println "attach_eh_frame, settle(None), size field and eight rejection controls passed"
