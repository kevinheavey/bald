import DynScratchSplit
open Relr Relr.Dynamic Relr.Dynamic.PltX86 Relr.Dynamic.Scratch Store

private def ok (img : ByteArray) (ws : List Write) : Bool :=
  ws.all fun w => w.offset+w.bytes.length ≤ img.size &&
    read (Elf.bytes img) w.offset w.bytes.length == w.bytes

private def edits (img : ByteArray) (ws : List Write) : IO Nat := do
  let mut count := 0
  for w in ws do
    for i in [w.offset,w.offset+w.bytes.length-1] do
      if ok (img.set! i (img[i]! ^^^ 1)) ws then throw (IO.userError "accepted PLT edit")
      count := count + 1
  return count

private def probes (results : ByteArray) : IO Unit := do
  let mut idx := 0
  let mut cases := 0
  for (g,r) in [(1,2),(0,2),(1,0),(1,1),(0,0)] do
    for missing in [:8] do
      let sec := fun i =>
        let hidden := missing.testBit i
        Section.mk (if hidden then 0x800000 else 32+128*i) (if hidden then 0x100000 else 97) hidden
      for n in [0,1,3] do
        let p : Plan := ⟨0,g,r,sec,Plan.classic n⟩
        let v : Bases := ⟨0x1000,0x1000,0x1000+g*0x4000,0x1000+r*0x4000⟩
        for marked in [false,true] do
          let syms := [7,5,257].take n
          let input := fun i => (i*37+71)%256
          if !p.valid (2^64-1) 416 then throw (IO.userError "unexpected output bound")
          -- Materialize the two copy queues once per case.
          let seeds := p.live.map (p.move p.disk p.pos input)
          let ws := p.writes v 0xd000 marked syms
          let scratch := seeds ++ ws
          let restores := p.live.map (p.move p.pos p.disk (queue (fun _ => 0) scratch))
          let out := queue input restores
          for j in [:416] do
            if out j != results[idx]!.toNat then
              throw (IO.userError s!"scratch {g} {r} {missing} {n} {marked} byte {j}")
            idx := idx + 1
          cases := cases + 1
  -- Split IBT has a fourth section at index 3. Test all four guards
  -- together with the two guards on the header and the first GOT word.
  let v : Bases := ⟨0x1000,0xd000,0x5000,0x9000⟩
  let f : Bases := ⟨32,416,160,288⟩
  let mut changes := 0
  for missing in [:16] do
    let m : Missing := ⟨missing.testBit 0,missing.testBit 1,missing.testBit 2,missing.testBit 3⟩
    for n in [0,1,3] do
      for marked in [false,true] do
        let ws := retain (guarded v f 0x11000 marked ([7,5,257].take n) m)
        let out := queue (fun i => (i*37+71)%256) ws
        let img := results.extract idx (idx+544)
        for j in [:544] do
          if out j != img[j]!.toNat then
            throw (IO.userError s!"split IBT {missing} {n} {marked} byte {j}")
        changes := changes + (← edits img ws)
        idx := idx + 544
        cases := cases + 1
  if idx != results.size || changes != 704 then throw (IO.userError "incomplete PLT probe coverage")
  IO.println s!"Matched {idx} bytes in {cases} Rust PLT writes including aliases, rejected {changes} split IBT edits"

private def links (dir : String) : IO Unit := do
  let lines := (← IO.FS.readFile (dir++"/cases")).trimAscii.toString.splitOn "\n"
  if lines.length != 12 then throw (IO.userError "missing PLT links")
  let mut changes := 0
  for line in lines do
    let some (lld::ibt::missing::marked::dynamic::x::y::p::b::g::r::pf::bf::gf::rf::[]) :=
        (line.splitOn " ").mapM String.toNat?
      | throw (IO.userError "bad PLT case")
    let name := s!"{dir}/case-{lld}-{ibt}-{missing}-{marked}.so"
    let img ← IO.FS.readBinFile name
    let syms := [x,y]
    let tagged := marked == 1
    let m : Missing := ⟨missing.testBit 0,missing.testBit 1,missing.testBit 2,missing.testBit 3⟩
    let v : Bases := ⟨p,b,g,r⟩
    let f : Bases := ⟨pf,bf,gf,rf⟩
    let ws := if ibt == 1 then retain (guarded v f dynamic tagged syms m) else
      let sec := fun i => match i with
        | 0 => Section.mk pf 48 m.lazy
        | 1 => Section.mk gf 40 m.got
        | _ => Section.mk rf 48 m.rel
      let plan : Plan := ⟨0,1,2,sec,Plan.classic 2⟩
      let q := (plan.execute v dynamic tagged syms (2^64-1) img.size (fun _ => 0)).1
      plan.live.map fun i => Write.mk (sec i).base (read q (sec i).base (sec i).size)
    if !ok img ws then throw (IO.userError s!"bad NOLOAD link {name}")
    changes := changes + (← edits img ws)
  if changes != 76 then throw (IO.userError "incomplete PLT image coverage")
  IO.println s!"Checked {lines.length} GNU and LLD PLT images, rejected {changes} edits"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected directory")
  probes (← IO.FS.readBinFile (dir++"/results"))
  links dir
