import DynScratchSplit
open Relr Relr.Dynamic Relr.Dynamic.PltX86 Relr.Dynamic.Scratch Store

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
  if idx != results.size then throw (IO.userError "wrong probe count")
  IO.println s!"Matched {idx} bytes in {cases} Rust PLT writes including aliases"

private def ok (img : ByteArray) (ws : List Write) : Bool :=
  ws.all fun w => w.offset+w.bytes.length ≤ img.size &&
    read (Elf.bytes img) w.offset w.bytes.length == w.bytes

private def links (dir : String) : IO Unit := do
  let lines := (← IO.FS.readFile (dir++"/cases")).trim.splitOn "\n"
  if lines.length != 48 then throw (IO.userError "missing PLT links")
  let mut edits := 0
  for line in lines do
    let some (ibt::missing::marked::dynamic::x::y::p::b::g::r::pf::bf::gf::rf::[]) := (line.splitOn " ").mapM String.toNat?
      | throw (IO.userError "bad PLT case")
    let name := s!"{dir}/case-{ibt}-{missing}-{marked}.so"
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
    for w in ws do
      for i in [w.offset,w.offset+w.bytes.length-1] do
        if ok (img.set! i (img[i]! ^^^ 1)) ws then throw (IO.userError "accepted PLT edit")
        edits := edits + 1
  IO.println s!"Checked all 48 classic and split IBT omission masks and marks, {edits} edits rejected"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected directory")
  probes (← IO.FS.readBinFile (dir++"/results"))
  links dir
