import IndexedList
import DynThinExtract
open Relr Relr.Dynamic Thin Flow.Input

private def label (name : NameBytes) := String.ofList (name.map Char.ofNat)
private def lines (path : String) : IO (List String) := do
  return (← IO.FS.readFile path).trimAscii.toString.splitOn "\n"

private def ensure (t : Bool) (reason : String) : IO Unit :=
  unless t do throw (IO.userError reason)

private def reject (a : Thin.Input) (lld : Bool) : IO Unit := do
  if let .ok _ := prepare a lld then throw (IO.userError "accepted damaged archive")

private def check (base : String) (a : Thin.Input) : IO (Nat × Nat × Nat) := do
  let v ← IO.ofExcept (prepare a true)
  let mut observed := ""
  for (i,o) in v.objects.indexed do
    let buf ← IO.FS.readBinFile s!"{base}.{i}.data"
    ensure (buf.data == o.data.data) s!"member data {i} differs"
    let names := atHeader (v.directory.getD []) o.h.pos
    observed := observed ++ s!"{o.h.pos}\t{o.h.size}\tlabel({label o.name})\t{String.intercalate "," (names.map label)}\n"
  ensure (observed == (← IO.FS.readFile (base ++ ".probe"))) s!"Rust preparation differs {observed}"
  let mut failures := 0
  for h in v.headers do
    for j in [48,58] do
      reject {a with ar := a.ar.set! (h.pos+j) 255} true
      failures := failures+1
    if let .index wide := role h.name then
      let w := if wide then 8 else 4
      let count := (v.directory.getD []).length
      for j in [0,w,(count+1)*w] do
        reject {a with ar := a.ar.set! (h.pos+60+j) 255} true
        failures := failures+1
  if a.thin then
    reject {a with fs := []} true
    reject {a with dir := string "wrong"} true
    failures := failures+2
    for o in v.objects do
      reject {a with ar := a.ar.set! (o.h.pos+1) 57} true
      failures := failures+1
  if v.directory.isNone then
    reject a false
    failures := failures+1
  return (v.objects.length,(v.directory.getD []).length,failures)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected archive directory")
  let path := fun f => dir ++ "/" ++ f
  let files ← lines (path "files")
  let fs ← files.mapM fun n => do pure (string n,← IO.FS.readBinFile (path n))
  let archiveNames ← lines (path "archives")
  let mut inputs := []
  let mut count := 0
  let mut slots := 0
  let mut changes := 0
  for n in archiveNames do
    let base := path ("lib/"++n)
    let input ← IO.FS.readBinFile base
    let a : Thin.Input := ⟨input,magic input true,string "lib",fs⟩
    try
      let (m,s,edits) ← check base a
      count := count+m
      slots := slots+s
      changes := changes+edits
    catch e => throw (IO.userError s!"{n}: {e}")
    inputs := (n,a)::inputs
  let manifest ← lines (path "cases")
  for line in manifest do
    let [out,mode,key,file] := line.splitOn " " | throw (IO.userError "bad command")
    let some a := inputs.lookup file | throw (IO.userError "archive missing")
    let b ← IO.FS.readBinFile (path out)
    let whole := key == "whole"
    let lld := mode == "ld.lld"
    let p : Archive.Policy := ⟨lld,!lld⟩
    let roots := if whole then [] else [string key]
    let v ← IO.ofExcept ((Thin.verify a p roots whole b).mapError (fun e => line ++ ": " ++ e))
    let xs := candidates v.objects false
    if let .ok _ := Archive.verify p (if whole then [string "s2"] else []) xs b then
      throw (IO.userError s!"accepted spurious extraction {line}")
    changes := changes+1
  ensure (archiveNames.length == 14 && manifest.length == 102) "incomplete archive suite"
  IO.println s!"Archive preparation matched {count} Rust members, {slots} index slots and {manifest.length} links in {archiveNames.length} archives, rejected {changes} changes"
