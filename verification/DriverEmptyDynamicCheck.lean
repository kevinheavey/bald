/-! Run alongside DriverWriterShortcutCheck on the same bald-output MIR.
That check fixes the creation and captures of the closures passed to the
joins. Here check their right operands through nested dispatch, stopping
at each callback or join. No coverage of panic cleanup or join internals. -/

private def block (i : Nat) (lines : List String) :=
  "    bb" ++ toString i ++ ": {\n" ++
    String.join (lines.map fun l => "        " ++ l ++ "\n") ++ "    }"

private def normal (blocks : List (List String)) :=
  String.intercalate "\n\n" (blocks.zipIdx.map fun (ls,i) => block i ls)

private def serialBlocks := normal [
  ["_5 = no_retag copy (_1.0: &{closure@crates/bald-output/src/lib.rs:243:20: 243:65});",
   "_6 = no_retag copy (_1.1: &bald_par::Par);",
   "_3 = {closure@crates/bald-output/src/lib.rs:330:51: 330:56} { dyn_side: copy _5, par: copy _6 };",
   "_7 = no_retag copy (_1.2: &{closure@crates/bald-output/src/lib.rs:273:19: 273:64});",
   "_8 = no_retag copy (_1.1: &bald_par::Par);",
   "_4 = {closure@crates/bald-output/src/lib.rs:330:77: 330:82} { eh_side: copy _7, par: copy _8 };",
   "_0 = serial_with::<ImageMut<'_>, Result<bald_output_plt::RelAddends, anyhow::Error>, Result<(), anyhow::Error>, {closure@crates/bald-output/src/lib.rs:330:51: 330:56}, {closure@crates/bald-output/src/lib.rs:330:77: 330:82}>(copy _2, move _3, move _4) -> [return: bb1, unwind continue];"],
  ["return;"]]

private def parallelBlocks := normal [
  ["_14 = no_retag copy (_1.0: &bool);",
   "_3 = copy (*_14);",
   "switchInt(move _3) -> [0: bb1, otherwise: bb4];"],
  ["_5 = <bald_output_plt::RelAddends as Default>::default() -> [return: bb2, unwind continue];"],
  ["_4 = Result::<bald_output_plt::RelAddends, anyhow::Error>::Ok(move _5);",
   "_15 = no_retag copy (_1.1: &{closure@crates/bald-output/src/lib.rs:341:32: 341:53});",
   "_7 = (copy _2,);",
   "_6 = <{closure@crates/bald-output/src/lib.rs:341:32: 341:53} as Fn<(&Par,)>>::call(copy _15, move _7) -> [return: bb3, unwind: bb9];"],
  ["_0 = (move _4, move _6);",
   "goto -> bb8;"],
  ["_16 = no_retag copy (_1.2: &bool);",
   "_8 = copy (*_16);",
   "switchInt(move _8) -> [0: bb5, otherwise: bb7];"],
  ["_17 = no_retag copy (_1.3: &{closure@crates/bald-output/src/lib.rs:336:33: 336:54});",
   "_10 = (copy _2,);",
   "_9 = <{closure@crates/bald-output/src/lib.rs:336:33: 336:54} as Fn<(&Par,)>>::call(copy _17, move _10) -> [return: bb6, unwind continue];"],
  ["_11 = Result::<(), anyhow::Error>::Ok(const ());",
   "_0 = (move _9, move _11);",
   "goto -> bb8;"],
  ["_18 = no_retag copy (_1.3: &{closure@crates/bald-output/src/lib.rs:336:33: 336:54});",
   "_12 = copy (*_18);",
   "_19 = no_retag copy (_1.1: &{closure@crates/bald-output/src/lib.rs:341:32: 341:53});",
   "_13 = copy (*_19);",
   "_0 = Par::join::<Result<bald_output_plt::RelAddends, anyhow::Error>, Result<(), anyhow::Error>, {closure@crates/bald-output/src/lib.rs:336:33: 336:54}, {closure@crates/bald-output/src/lib.rs:341:32: 341:53}>(copy _2, move _12, move _13) -> [return: bb8, unwind continue];"],
  ["return;"]]

private def check (mir : String) (ordinal : Nat) (expected : String) : Bool := Id.run do
  let name := "\nfn write_parallel::{closure#10}::{closure#" ++ toString ordinal ++ "}("
  let [_,tail] := mir.splitOn name | return false
  let body :: _ :: _ := tail.splitOn "\n}" | return false
  let [_,rest] := body.splitOn "\n    bb0: {" | return false
  let code := "    bb0: {" ++ rest
  return code == expected || code.startsWith (expected ++ "\n\n    bb9 (cleanup): {")

private def valid (mir : String) :=
  check mir 1 serialBlocks && check mir 5 parallelBlocks

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected bald-output MIR path")
  let mir ← IO.FS.readFile file
  unless valid mir do throw (IO.userError "write_sections nested dispatch mismatch")
  for (a,b) in [
      ("_14 = no_retag copy (_1.0: &bool)", "_14 = no_retag copy (_1.2: &bool)"),
      ("0: bb1, otherwise: bb4", "0: bb4, otherwise: bb1"),
      ("0: bb5, otherwise: bb7", "0: bb7, otherwise: bb5"),
      ("call(copy _15, move _7)", "call(copy _17, move _7)"),
      ("copy _2, move _3, move _4", "copy _2, move _4, move _3")] do
    if valid (mir.replace a b) then throw (IO.userError ("accepted mutation of " ++ a))
  IO.println "write_sections nested dispatch and five rejection controls passed"
