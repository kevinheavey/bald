import IndexedList
import DynRestartOrder
open Relr Relr.Dynamic Restart Flow.Input

private def predict (bits : Nat) : String × Bool :=
  let bit := bits.testBit
  let mode := choice (bit 0) false (bit 1)
  let prior : Pick := ⟨0,(bit 10).toNat,false,false,false,bit 6,false⟩
  let current : Pick := ⟨0,0,bit 3,bit 4,bit 5,bit 6,bit 8⟩
  let xs := (if bit 7 then [Event.pick prior] else []) ++ [Event.pick current] ++
    (if bit 9 then [Event.symbol 0 1 (!(bit 11)) (bit 6)] else [])
  let watched := mode == .watched
  let state := (if watched then xs else []).foldl Restart.apply {}
  let abort := stop mode (bit 1) state.conflict (bit 2)
  let retry := replay mode state.conflict (bit 2) (!(bit 7) || !(bit 10))
  let m := if watched then 1 else if mode == .depth then 2 else 0
  let k := if retry == some .depth then 2 else if retry == some .scan then 3 else 0
  (s!"{m} {state.conflict.toNat} {abort.toNat} {k}",k != 0)

private def labels (xs : List Archive.File) := xs.flatMap (fun x => Archive.namesOf x.syms)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected directory")
  let path := fun n => dir ++ "/" ++ n
  let lines := (← IO.FS.readFile (path "results")).trimAscii.toString.splitOn "\n"
  unless lines.length == 4096 do throw (IO.userError "incomplete Rust probe")
  let mut retries := 0
  for (i,s) in lines.indexed do
    let (pred,again) := predict i
    unless pred == s do throw (IO.userError s!"row {i}: predicted {pred}, found {s}")
    if again then retries := retries+1
  let cases := (← IO.FS.readFile (path "cases")).trimAscii.toString.splitOn "\n"
  let mut rejected := 0
  let mut diverge := 0
  for line in cases do
    let [id,flavor,lib,src,cycle] := line.splitOn " " | throw (IO.userError "bad case")
    let lld := flavor == "ld.lld"
    let ar ← IO.FS.readBinFile (path lib)
    let view ← IO.ofExcept (Thin.prepare ⟨ar,false,[],[]⟩ lld)
    let fs := Thin.candidates view.objects false
    let roots := [string "a"]
    let gnu := (Archive.run ⟨false,true⟩ fs.length (Archive.initial roots) fs).chosen
    let depth := (Link.schedule {lld := true,forced := roots} ⟨[],fs⟩).map Prod.snd
    if !(labels gnu).isPerm (labels depth) then diverge := diverge+1
    let expected := labels (if lld then depth else gnu)
    for tag in [0,1] do
      let file ← IO.FS.readBinFile (path s!"{id}.{tag}.so")
      let out ← IO.ofExcept (Archive.symbols file false)
      let actual := Archive.namesOf out
      unless actual.isPerm expected do
        throw (IO.userError s!"{line}/{tag}: expected {expected}, found {actual}")
      if actual.isPerm expected.tail then throw (IO.userError "accepted missing member")
      if actual.isPerm (expected++expected) then throw (IO.userError "accepted duplicated members")
      rejected := rejected+2
    let why := (← IO.FS.readFile (path s!"{id}.why")).trimAscii.toString.splitOn "\n"
    unless why.head? == some "reference\textracted\tsymbol" && why.length == expected.length+1 do
      throw (IO.userError s!"stale reasons {id}")
    let member := fun j : Nat => s!"{lib}({j}.o)"
    let needed := (List.range 4).filter fun j => expected.contains (string s!"marker_{j}")
    let mut seen := []
    for row in why.tail do
      let [fromFile,toFile,symbol] := row.splitOn "\t" | throw (IO.userError row)
      let some target := needed.find? (fun j => member j == toFile) | throw (IO.userError row)
      let edge := match target with
        | 0 => fromFile == src && symbol == "a"
        | 1 => (fromFile == member 0 && symbol == "c") ||
          (fromFile == member (if cycle == "0" then 0 else 3) && symbol == "b")
        | 2 => fromFile == member 0 && symbol == "c"
        | _ => symbol == "d" && (fromFile == member 1 || (cycle == "1" && fromFile == member 0))
      unless edge do throw (IO.userError s!"spurious reason {row}")
      seen := target::seen
    unless seen.isPerm needed do throw (IO.userError s!"missing extraction reason {id}")
  unless diverge > 0 && cases.length == 192 do throw (IO.userError "no discriminating cases")
  IO.println s!"Archive replay: {lines.length} Rust cases with {retries} retries, {cases.length*2} links, {diverge} distinct-policy cases and {rejected} controls"
