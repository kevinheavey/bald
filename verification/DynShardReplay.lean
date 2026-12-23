import IndexedList
import DynPhysicalProbe
import DynFlowInput

open Relr Relr.Dynamic Shard Flow.Input Elf

private def numbers (line : String) : IO (List Nat) := do
  let some xs := ((line.splitOn " ").drop 1).mapM String.toNat?
    | throw (IO.userError "invalid Rust values")
  return xs

private def probe (root : String) (exactMode : Bool) : IO (Array Pool.Fragment) := do
  let lines := (← IO.FS.readFile (root ++ (if exactMode then "/exact" else "/fast"))).trimAscii.toString.splitOn "\n"
  let flag::lines := lines | throw (IO.userError "missing merge mode")
  unless flag == (if exactMode then "exact 1" else "exact 0") do
    throw (IO.userError "wrong merge feature selection")
  unless lines.length == 91+3*596+1 do throw (IO.userError "missing Rust cases")
  let mut values := #[]
  for (i,line) in (lines.take 91).indexed do
    let [k,h,h2,a,b] ← numbers line | throw (IO.userError "bad hash record")
    let x : Pool.Fragment := ⟨[k,0,0,0],2,h,h2⟩
    unless k == i+1 && Pool.shard 16 x == a && Pool.shard 32 x == b do
      throw (IO.userError "wrong fragment bucket")
    values := values.push x
  let [pos,stop] ← numbers lines.getLast! | throw (IO.userError "missing growth record")
  unless Physical.wrapped exactMode == (some pos,stop) do throw (IO.userError "wrong growth order")
  IO.println s!"Wrapped cluster: exact={exactMode}, owner={pos}, size={stop}"
  let mut rejected := 0
  for scenario in List.range 3 do
    let mut table := Probe.blank 16
    let mut cursor := 0
    let mut state := Pool.empty
    for (i,line) in ((lines.drop (91+scenario*596)).take 596).indexed do
      let [mode,k,exp,h,h2,out,own,stop] ← numbers line | throw (IO.userError "bad probe record")
      let x : Pool.Fragment := ⟨List.replicate (k%7+1) k,exp,h,h2⟩
      if mode != scenario || k != i*73%149 || own > 1 then throw (IO.userError "bad input sequence")
      if mode == 2 && !exactMode then
        unless h == 15 && h2 == 0 do throw (IO.userError "missing forced collision")
        let tag : Probe.Tag := fun _ => 15
        let found := Fast.inspect tag (fun _ => 0) table x
        if !Fast.sameBytes x found then rejected := rejected+1
        if let some r := found then
          unless own == 0 && out == r.pos do throw (IO.userError "wrong hash alias")
        else
          let pos := Place.Mir.up cursor x.align
          unless own == 1 && out == pos do throw (IO.userError "wrong hash owner")
          table := Probe.put tag (Physical.reserveZero tag table) ⟨x,pos,true⟩
          cursor := pos+x.bytes.length
        unless stop == cursor do throw (IO.userError "bad hash cursor")
        continue
      let next := Pool.step state x
      unless mode == scenario && k == i*73%149 && (mode != 2 || (h == 15 && h2 == 0)) &&
          next.entries.getLast? == some ⟨x,out,own == 1⟩ && own < 2 && stop == next.data.length do
        throw (IO.userError s!"disagreed on {line}, expected {repr next.entries.getLast?}")
      state := next
  if !exactMode && rejected == 0 then throw (IO.userError "no false aliases rejected")
  IO.println s!"Merge probes: exact={exactMode}, 1788 decisions, 596 forced collisions, {rejected} wrong aliases detected"
  return values

private def readBytes (b : ByteArray) (s : Section) : List Nat :=
  (b.extract s.off (s.off+s.size)).data.toList.map UInt8.toNat

private def input (root : String) (values : Array Pool.Fragment) :
    IO (List Chunk × List (String × Pool.Fragment)) := do
  let mut files := []
  let mut constants := []
  for i in List.range 6 do
    let b ← IO.FS.readBinFile (root ++ s!"/f{i}.o")
    let ss ← IO.ofExcept (sections b true)
    let mut chunk := []
    for j in List.range 4 do
      let sec ← IO.ofExcept (Flow.Input.find ss s!".data.x{i}_{j}" 1)
      let a := number b (number b 40 8+64*sec.idx+48) 8
      unless readBytes b sec == [1+i*4+j] do throw (IO.userError "bad section input")
      let x : Merge.Input := {file := i,index := j,name := sec.name,flags := 3,kind := 1,
                              align := a,size := sec.size}
      chunk := chunk ++ [Merge.Claim.mk x (string ".data") 0 .keep]
    files := files ++ [chunk]
    let c ← IO.ofExcept (Flow.Input.find ss ".rodata.cst4" 1)
    unless c.size == 37*4 && c.stride == 4 do throw (IO.userError "bad pool input")
    for j in List.range 37 do
      let v := number b (c.off+j*4) 4
      unless v > 0 && v ≤ values.size do throw (IO.userError "unexpected constant")
      let some x := values[v-1]? | throw (IO.userError "missing constant")
      constants := constants ++ [(s!"c{i}_{j}",x)]
  return (files,constants)

private def symbols (b : ByteArray) (ss : List Section) : Except String (List (NameBytes × Nat × Nat)) := do
  let syms ← Flow.Input.find ss ".symtab" 2
  let names ← Flow.Input.find ss ".strtab" 3
  unless syms.stride == 24 && syms.link == names.idx && syms.size%24 == 0 do throw "bad symbol table"
  (List.range (syms.size/24)).mapM fun i => do
    let p := syms.off+24*i
    let n ← Dir.nameAt b names.table (number b p 4)
    return (n,number b (p+6) 2,number b (p+8) 8)

private def verify (b : ByteArray) (chunks : List Chunk)
    (constants : List (String × Pool.Fragment)) (size : Nat) : Except String Unit := do
  let ss ← sections b false
  let symbols ← symbols b ss
  let check (s : Section) (name : String) (off : Nat) : Except String Unit := do
    let n := string name
    unless symbols.find? (fun r => r.1 == n) == some (n,s.idx,s.addr+off) do
      throw s!"symbol {name} expected at {s.addr+off}"
  -- Large links place each section on its own too, without holes between files.
  let files := [chunks.flatten]
  let data ← Flow.Input.find ss ".data" 1
  unless fits false 0 files && last false 0 files == data.size do
    throw s!"bad packed size {data.size}, expected {last false 0 files}"
  let mut expected := Array.replicate data.size 0
  for r in place false 0 files do
    let i := r.claim.input.file
    let j := r.claim.input.index
    check data s!"x{i}_{j}" r.start
    expected := expected.set! r.start (1+i*4+j)
  unless expected.toList == readBytes b data do throw "wrong packed data"
  let ro ← Flow.Input.find ss ".rodata" 1
  let store := Pool.finish (if size == 128 then 32 else 16) (constants.map Prod.snd)
  unless store.data == readBytes b ro do throw s!"wrong merged bytes for size {size}"
  for (name,x) in constants do
    let some r := store.entries.find? (fun e => e.fragment == x && e.owned)
      | throw "missing owner"
    check ro name r.pos
  if size > 1 then
    let d ← Flow.Input.find ss ".debug_str" 1
    unless readBytes b d == List.replicate (size-1) 120 ++ [0] do throw "wrong giant merge"

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected test directory")
  let values ← probe root false
  let exactValues ← probe root true
  unless values == exactValues do throw (IO.userError "scan hash disagreement")
  let (chunks,constants) ← input root values
  let lines := (← IO.FS.readFile (root ++ "/cases")).trimAscii.toString.splitOn "\n"
  unless lines.length == 16 do throw (IO.userError "missing shard links")
  for line in lines do
    let [name,mode] := line.splitOn " " | throw (IO.userError "bad case")
    let some size := mode.toNat? | throw (IO.userError "bad mode")
    let b ← IO.FS.readBinFile (root ++ "/" ++ name)
    IO.ofExcept (verify b chunks constants size)
    let ss ← IO.ofExcept (sections b false)
    for sec in [".data",".rodata"] do
      let s ← IO.ofExcept (Flow.Input.find ss sec 1)
      let bad := b.set! s.off (b.get! s.off + 1)
      if (verify bad chunks constants size).toOption.isSome then
        throw (IO.userError "accepted changed payload")
  IO.println "Shard layout: 16 links, 3936 symbol addresses, 32 rejected byte mutations"
