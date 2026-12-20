import DynMergePool
import DynMergeImage
open Relr Relr.Dynamic Merge Flow.Input

private def rules (dir : String) (custom : Bool) : IO (List Rule) := do
  if !custom then return []
  let text ← IO.FS.readFile (dir++"/rules")
  (text.trimAscii.toString.splitOn "\n").mapM fun line => do
    let [out,n,k] := line.splitOn " " | throw (IO.userError "missing claim")
    let order ← match k with
      | "keep" => pure Order.keep
      | "byName" => pure Order.byName
      | "byAlign" => pure Order.byAlign
      | "byNameAlign" => pure Order.byNameAlign
      | "byAlignName" => pure Order.byAlignName
      | _ => throw (IO.userError "unknown comparator")
    return ⟨str (n.dropEnd 1 |>.toString),false,if out == "/DISCARD/" then none else some (str out),order⟩

private def changeByte (b : ByteArray) (p : Nat) := b.set! p (b[p]! ^^^ 1)

private def check (dir : String) (rs : List Rule) (mode shared : String) (n : Nat) :
    IO (Nat × Nat) := do
  let path := s!"{dir}/{mode}{shared}-{n}"
  let inputs ← (List.range n).reverse.mapM fun i => IO.FS.readBinFile s!"{dir}/{i}.o"
  let b ← IO.FS.readBinFile path
  let lld := mode == "ld.lld"
  let claims ← IO.ofExcept (plan lld rs inputs)
  let result := Merge.verify lld false rs inputs b
  if let .error msg := result then throw (IO.userError s!"{path} {msg}")
  let names := bins rs claims
  let outputs ← IO.ofExcept (sections b false)
  let some dst := outputs.find? (fun x => names.contains x.name && x.kind == 1)
    | throw (IO.userError "no file-backed bin")
  let h := Elf.number b 40 8 + 64*dst.idx
  let some claim := (bucket claims dst.name).head? | throw (IO.userError "empty group")
  let some src := inputs[claim.input.file]? | throw (IO.userError "missing file")
  let k := Elf.number src 40 8 + 64*claim.input.index
  let mut controls := 0
  for p in [h,h+4,h+8,h+24,h+32,h+48,dst.off] do
    if let .ok _ := Merge.verify lld false rs inputs (changeByte b p) then
      throw (IO.userError s!"accepted output change in {path} at {p}")
    controls := controls+1
  for p in [k,k+32,k+33,claim.input.off] do
    let changed := inputs.set claim.input.file (changeByte src p)
    if let .ok _ := Merge.verify lld false rs changed b then
      throw (IO.userError s!"accepted input change in {path} at {p}")
    controls := controls+1
  return (claims.length,controls)

private def symtab (b : ByteArray) (ss : List Section) (idx : Nat) :
    Except String (List (Merge.Name × Nat)) := do
  let sym ← find ss ".symtab" 2
  let names ← find ss ".strtab" 3
  Elf.need (sym.link == names.idx && sym.stride == 24 && sym.size%24 == 0) "bad symbol table"
  let ps := (List.range (sym.size/24)).map fun i => sym.off+24*i
  let selected := ps.filter (fun p => Elf.number b (p+4) 1 == 16 && Elf.number b (p+6) 2 == idx)
  selected.mapM fun p => do
    let n ← Dir.nameAt b names.table (Elf.number b p 4)
    return (n,Elf.number b (p+8) 8)

private def entries (b : ByteArray) (strings : Bool) :
    Except String (List (Merge.Name × Merge.Name)) := do
  let ss ← sections b true
  let data ← find ss (if strings then ".ms" else ".mn") 1
  Elf.need (data.stride == (if strings then 1 else 4) &&
    flagsAt b data == (if strings then 50 else 18) && alignAt b data == 1) "bad merge class"
  let positions ← symtab b ss data.idx
  let sorted := stable (fun a b => decide (a.2 ≤ b.2)) positions
  let mut p := 0
  let mut result := []
  for (n,start) in sorted do
    Elf.need (start == p) "missing input entry"
    let rest := (List.range (data.size-p)).map fun k => Elf.number b (data.off+p+k) 1
    let len := if strings then (rest.takeWhile (· != 0)).length + 1 else 4
    Elf.need (len ≤ rest.length) "unterminated merge entry"
    result := (n,rest.take len)::result
    p := p+len
  Elf.need (p == data.size) "unlabelled bytes"
  return result.reverse

private def pool (files : List ByteArray) (b : ByteArray) (strings tails : Bool) :
    Except String (Nat × List Nat) := do
  let inputs := (← files.mapM (fun f => entries f strings)).flatten
  let data := inputs.map Prod.snd
  let owners := Pool.kept tails data
  let ss ← sections b false
  let dest ← find ss (if strings then ".pool" else ".const") 1
  let syms ← symtab b ss dest.idx
  let actual := (List.range dest.size).map (fun i => Elf.number b (dest.off+i) 1)
  Elf.need (actual == owners.flatten && syms.length == inputs.length) "deduplicated bytes differ"
  for (n,x) in inputs do
    let some off := Pool.locate tails data x | throw "missing owner"
    Elf.need (syms.lookup n == some (dest.addr+off) &&
      (actual.drop off).take x.length == x) "incorrect merge offset"
  let sym ← find ss ".symtab" 2
  let some p := (List.range (sym.size/24)).find? (fun i => Elf.number b (sym.off+24*i+4) 1 == 16 &&
    Elf.number b (sym.off+24*i+6) 2 == dest.idx) | throw "no owner symbol"
  return (inputs.length,[dest.off,dest.off+dest.size-1,sym.off+24*p+8])

private def runPools (root : String) : IO Unit := do
  let mut observations := 0
  let mut controls := 0
  for mode in ["ld.bfd","ld.lld"] do
    for level in [1,2] do
      for files in [1,2,3] do
        let path := s!"{root}/{mode}-{level}-{files}.so"
        let b ← IO.FS.readBinFile path
        let bs ← (List.range files).mapM fun i => IO.FS.readBinFile s!"{root}/pool{i}.o"
        for strings in [true,false] do
          let checkPool := fun bytes => pool bs bytes strings (strings && (mode == "ld.bfd" || level == 2))
          let result := checkPool b
          if let .error msg := result then throw (IO.userError s!"{path} {strings} {msg}")
          let (count,positions) ← IO.ofExcept result
          observations := observations + count
          for p in positions do
            if let .ok _ := checkPool (changeByte b p) then
              throw (IO.userError s!"accepted merge mutation at {p}")
            controls := controls+1
  IO.println s!"SHF_MERGE: 12 links, {observations} symbols and {controls} rejected changes"

private def compareRust (row : List Nat) : Bool :=
  match row with
  | 0::flags::kind::rank::len::bs =>
    let name := bs.take len
    Rust.canonical name == bs.drop len && Rust.rank name flags kind == rank
  | [1,size,result] => Rust.reserve size == result
  | 2::mode::yes::a::b::len::bs => Id.run do
    let kinds := [Order.keep,.byName,.byAlign,.byAlignName,.byNameAlign,.reverseName]
    let some kind := kinds[mode]? | return false
    let item := fun n align => Merge.Input.mk 0 0 n 0 1 align 0 0 0
    return compareInputs kind (item (bs.take len) a) (item (bs.drop len) b) == (yes == 1)
  | 3::lld::len::bs => fill true (lld == 1) len == bs
  | _ => false

private def runProbe (root : String) : IO Unit := do
  let text ← IO.FS.readFile (root ++ "/probe.txt")
  let lines := text.trimAscii.toString.splitOn "\n"
  unless lines.length == 1284 do throw (IO.userError s!"missing probe rows {lines.length}")
  for line in lines do
    let some row := (line.splitOn " ").mapM String.toNat? | throw (IO.userError "probe syntax")
    unless compareRust row do throw (IO.userError s!"mismatch with Rust {line}")
  IO.println s!"Section names, rank, incremental slots, order and fill: {lines.length} Rust comparisons"

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "fixture directory")
  runProbe root
  let mut counts := (0,0)
  for custom in [false,true] do
    let path := root ++ (if custom then "/script" else "/builtin")
    let rs ← rules path custom
    for mode in ["ld.bfd","ld.lld"] do
      for shared in ["-static","-shared"] do
        for n in [1,2,3,6] do
          let (claims,rejects) ← check path rs mode shared n
          counts := (counts.1+claims,counts.2+rejects)
  IO.println s!"Section merging: 32 Bald links, {counts.1} input contributions, {counts.2} rejected changes"
  runPools root
