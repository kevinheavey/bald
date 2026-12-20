import IndexedList
import DynExportIndex
import DynDirectory

open Relr Relr.Dynamic.Index.Mir Relr.Elf Relr.Dynamic Relr.Dynamic.Index Relr.Dynamic.Export

private def probe (line : String) : Except String Unit := do
  let some (n::aliases::ids) := (line.splitOn " ").mapM String.toNat?
    | throw "invalid ordering probe"
  let rows : List Row := (List.range' 2 n).map fun i =>
    ⟨[255,BitVec.ofNat 8 (i%13+1),BitVec.ofNat 8 (i%31+1)],i,
      decide (i ≥ 2+n-aliases),1+4*i,i+1⟩
  need (ids == [0,1] ++ (order rows).map Row.id) "wrong old-to-new permutation"

private def raw (s : String) : NameBytes := s.toUTF8.data.toList.map UInt8.toNat
private def isAlias (s : DynSym) := (raw "alias").isPrefixOf s.name

private def decode (n : Nat) (b : ByteArray) : Except String (DynDir × List DynSym) := do
  let d ← readDirExe b (some (raw "main"))
  let syms ← readSymbols b d (← hashCount b d.ss d.ts)
  let some target := syms.find? (fun s => s.name == raw "mydata")
    | throw "copy target missing"
  let aliases := syms.filter isAlias
  need (aliases.length == n && target.shndx != 0 &&
    aliases.all fun a => a.value == target.value && a.shndx == target.shndx)
    "copy alias omitted or retargeted"
  need ((syms.drop 1).all (fun s => s.shndx != 0)) "unexpected unhashed symbols"
  return (d,syms.drop 1)

private def comparePair (n : Nat) (plain b : ByteArray) : Except String Unit := do
  let (_,before) ← decode n plain
  let (d,after) ← decode n b
  need ((before.drop (before.length-n)).all isAlias) "alias suffix expected"
  -- The SysV-only lld flavor uses file ranks. Restore the copy-before-exports
  -- input sequence of these fixtures before computing the GNU bucket order.
  let before := before.filter (fun s => s.name == raw "mydata") ++
    before.filter (fun s => s.name != raw "mydata")
  let xs : List Row := before.indexed.map fun p =>
    ⟨p.2.name.map (BitVec.ofNat 8),p.1,isAlias p.2,0,0⟩
  let ys := order xs
  let names := ys.map Row.spelling
  let expected := fun actual => (actual == names)
  need (expected (after.map DynSym.name)) "wrong .dynsym order in output"
  let s := shape 1 xs.length 64
  let some v := run s 0 blank (ys.map Row.hash) | throw "producer rejected computed order"
  let data := wire s xs.length v
  let some addr := d.ts.lookup 0x6ffffef5 | throw "missing GNU hash"
  let some off := Mapping.mapRange d.ss b.size addr data.length | throw "unmapped GNU hash"
  let matchesWire := fun image => Store.read (Elf.bytes image) off data.length == data
  need (matchesWire b) "wrong GNU hash bytes"
  let pos := off+16+8*s.words
  need (!matchesWire (b.set! pos (b.get! pos ^^^ 1))) "corrupt bucket accepted"
  let some sym := d.ts.lookup 6 | throw "missing DT_SYMTAB"
  let some start := Mapping.mapRange d.ss b.size sym (24*(1+xs.length))
    | throw "unmapped DT_SYMTAB"
  -- Exchange the first and last st_name references without corrupting either string.
  let mut bad := b
  for i in [:4] do
    let a := start + 24 + i
    let z := start + 24*xs.length + i
    bad := (bad.set! a (b.get! z)).set! z (b.get! a)
  let altered ← readSymbols bad d (xs.length+1)
  need (!expected ((altered.drop 1).map DynSym.name)) "misassigned indices accepted"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected replay directory")
  let root := System.FilePath.mk path
  let lines ← IO.FS.lines (root / "order")
  if lines.size != 27 then throw (IO.userError "missing probe results")
  for line in lines do IO.ofExcept (probe line)
  for n in [1,7,8,19,64,257] do
    for mode in ["ld.lld","ld.bfd"] do
      let read := fun style => IO.FS.readBinFile (root / s!"{mode}-{n}-{style}")
      IO.ofExcept (comparePair n (← read "sysv") (← read "both"))
  IO.println "GNU export order matched 27 Rust traces and 12 ELF pairs, rejected 24 mutations"
