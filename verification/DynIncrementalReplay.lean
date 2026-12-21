import IndexedList
import DynLoaded
import DynIncrementalExports
import DynIncrementalBare

open Relr.Dynamic.Incremental

private def expected (code : Nat) : String := Id.run do
  let table : Table := [(2,[1],[88]),(5,[1],[89]),(9,[3],[88])]
  let select (p : Nat → Bool) := table.indexed.filterMap fun (j,e) => if p j then some e.1 else none
  let state (j : Nat) := code / (4^j) % 4
  let old := Image.mk table (select fun j => code.testBit (6+j)) [] []
  let out := Bare.apply old (select fun j => state j != 0) (select fun j => state j ≥ 2)
    (select fun j => state j == 3)
  let count := (out.table.map fun e => e.2.1).eraseDups.length
  let parts := out.table.map fun (i,k) =>
    let raw := if i == 5 then 0x8005 else i
    let flags := if out.must.contains i then 0 else 2
    s!"{k.1.headD 0}/{raw}/{flags}"
  return String.intercalate " " (s!"{code} {count} {if out == old then 0 else 1}" :: parts)

private def bareCases (path : String) : IO Unit := do
  let lines ← IO.FS.lines path
  unless lines.size == 512 do throw (IO.userError "incomplete requirement cases")
  for h : i in [:lines.size] do
    unless lines[i] == expected i do
      throw (IO.userError s!"bare case {i}: {lines[i]} vs {expected i}")


private def readDso (path : String) : IO Opened := do
  IO.ofExcept (reopen (← IO.FS.readBinFile path))

private def nat (s : String) : IO Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw (IO.userError s)

private def live (path stem : String) : IO (List Relr.Dynamic.Observation) := do
  let header :: lines := (← IO.FS.lines (path ++ stem ++ ".live")).toList
    | throw (IO.userError "missing observations")
  let [a,b,c] := header.splitOn " " | throw (IO.userError header)
  let provider ← nat b
  let slots ← nat c
  let program ← IO.ofExcept (Relr.Dynamic.verify
    ⟨← IO.FS.readBinFile (path ++ stem),← nat a,none⟩
    [⟨← IO.FS.readBinFile (path ++ "lib.so"),provider,none⟩])
  let [root,_] := program.objects | throw (IO.userError "incorrect provider count")
  let observed := program.observed root slots provider
  let bytes := fun (s : String) => s.toList.map Char.toNat
  let expected ← lines.mapM fun line => do
    let [pos,name,ver,addr] := line.splitOn " " | throw (IO.userError line)
    return (← nat pos,some (bytes name),some (bytes ver),
      some (Relr.Dynamic.offset64 (← nat addr) provider))
  unless observed == expected do throw (IO.userError s!"{stem} incorrect loaded words")
  return observed

def main (args : List String) : IO Unit := do
  let (dir,reference) ← match args with
    | [dir] => do
      bareCases (dir ++ "/bare")
      pure (dir,false)
    | ["--reference",dir] => pure (dir,true)
    | _ => throw (IO.userError "expected [--reference] incremental fixtures")
  let mut changedIndex := false
  for series in ["imports","exports"] do
    let path := dir ++ "/" ++ series ++ "/"
    let mut prev := empty
    let mut edits : List Edit := []
    for route in ← IO.FS.lines (path ++ "routes") do
      let [kind,num] := route.splitOn " " | throw (IO.userError route)
      let warm ← readDso (path ++ num ++ ".warm")
      let cold ← readDso (path ++ num ++ ".cold")
      if series == "imports" then
        let a ← live path (num ++ ".warm")
        let b ← live path (num ++ ".cold")
        unless a == b do throw (IO.userError s!"{num} changed targets")
      let replace := kind != "full"
      let matchesFresh := fun (o : Opened) =>
        checkPair prev o cold replace &&
          (!reference || series != "exports" || Exports.agree o.obj cold.obj)
      unless matchesFresh warm do
        throw (IO.userError s!"{series}/{route}: mismatch {repr warm.image} vs {repr cold.image}")
      if !(decide (warm.table.Perm cold.table)) then changedIndex := true
      if kind == "replace" then
        unless fast prev (cold.revision true) do throw (IO.userError "unexpected model refusal")
      for label in (← IO.FS.lines (path ++ "controls")) do
        let [idx,suffix] := label.splitOn " " | throw (IO.userError label)
        if idx == num then
          let bad ← IO.FS.readBinFile (path ++ suffix)
          if let .ok corrupt := reopen bad then
            if matchesFresh corrupt then throw (IO.userError s!"accepted {label}")
      edits := ⟨warm,cold,replace⟩ :: edits
      prev := warm.image
    unless replay empty edits.reverse do throw (IO.userError "history mismatch")
  unless changedIndex do throw (IO.userError "never exercised sparse indices")
