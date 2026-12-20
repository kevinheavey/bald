import IndexedList
import DynDirectory
import DynIndex

open Relr Relr.Elf Relr.Dynamic Relr.Dynamic.Index Relr.Dynamic.Index.Mir

private def compareImage (b : ByteArray) (expected : Nat) : Except String Unit := do
  let d ← readDir b
  let n ← hashCount b d.ss d.ts
  let syms ← readSymbols b d n
  let names := syms.map DynSym.name
  let exports := (syms.indexed.filter fun e => e.2.shndx != 0).map Prod.fst
  need (exports.length == expected && exports == List.range' (n-expected) expected)
    "export suffix mismatch"
  let s := shape (n-expected) expected 64
  let hashes := (names.drop s.first).map (fun name => direct seed (name.map (BitVec.ofNat 8)))
  need (hashes == (names.drop s.first).map HashIndex.gnuHash) "direct hash mismatch"
  for name in names do
    let bytes := (name ++ [0,255,1,65]).map (BitVec.ofNat 8)
    need (cstr bytes == HashIndex.gnuHash name) "C-string hash mismatch"
  let some v := run s 0 blank hashes | throw "producer rejected order"
  let data := wire s expected v
  let some addr := d.ts.lookup 0x6ffffef5 | throw "GNU table missing"
  let some off := Mapping.mapRange d.ss b.size addr data.length | throw "unmapped table"
  let matchesWire := fun image => Store.read (Elf.bytes image) off data.length == data
  need (matchesWire b && checkHashes b d.ss d.ts names exports) "serialized producer disagrees"
  let t := table s v expected
  for i in exports do
    need (t.candidates names exports (names.getD i []) == [i]) "lost or ambiguous symbol"
  let fields := [0,4,8,12,16,16+8*s.words] ++
    (if expected == 0 then [] else [data.length-4,data.length-1])
  for pos in fields do
    let bad := b.set! (off+pos) (b.get! (off+pos) ^^^ 1)
    need (!matchesWire bad) "corrupt GNU hash accepted"

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected fixture directory")
  for n in [0,1,5,6,7,8,17,32,129] do
    for style in ["gnu","both"] do
      let file := System.FilePath.mk root / s!"{n}-{style}.so"
      IO.ofExcept (compareImage (← IO.FS.readBinFile file) n)
  if (run (shape 1 8 64) 0 blank [1,0]).isSome then
    throw (IO.userError "descending buckets accepted")
  IO.println "Bald GNU hash producer matched 18 linked files, rejected 140 corruptions and descending order"
