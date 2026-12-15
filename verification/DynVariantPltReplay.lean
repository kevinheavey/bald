import DynVariantPlt
import DynFlowInput
open Relr Relr.Dynamic Relr.Dynamic.Variant.Plt Scratch PltX86 Store Flow.Input

private def probes (results : ByteArray) : IO Unit := do
  let mut idx := 0
  let mut cases := 0
  for s in [Style.lazy,.eager,.combined] do
    for (g,r) in [(1,2),(0,2),(1,0),(1,1),(0,0)] do
      for missing in [:8] do
        let sec := fun i =>
          let hidden := missing.testBit i
          Scratch.Section.mk (if hidden then 0x800000 else 32+192*i)
            (if hidden then 0x100000 else 161) hidden
        for n in [0,1,3] do
          let p : Scratch.Plan := ⟨0,g,r,sec,needs s n⟩
          let v : Bases := ⟨0x1000,0x1000,0x1000+g*0x4000,0x1000+r*0x4000⟩
          for marked in [false,true] do
            let syms := [7,5,257].take n
            let input := fun i => (i*37+71)%256
            if !p.valid (2^64-1) 608 then throw (IO.userError "unexpected PLT bounds")
            let seeds := p.live.map (p.move p.disk p.pos input)
            let scratch := seeds ++ writes p v s 0xd000 marked syms
            let restores := p.live.map (p.move p.pos p.disk (queue (fun _ => 0) scratch))
            let out := queue input restores
            for i in [:608] do
              let actual := results[idx]!.toNat
              if out i != actual then
                throw (IO.userError s!"{repr s} {g} {r} {missing} {n} {marked} byte {i}: {out i} vs {actual}")
              idx := idx + 1
            cases := cases + 1
  unless idx == results.size && cases == 720 do throw (IO.userError "writer coverage changed")
  IO.println s!"Retpoline and combined IBT: {idx} bytes in {cases} Rust writer cases"

private def accept (b : ByteArray) (ws : List Write) :=
  ws.all fun w => w.offset+w.bytes.length ≤ b.size &&
    read (Elf.bytes b) w.offset w.bytes.length == w.bytes

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected directory")
  probes (← IO.FS.readBinFile (dir++"/results"))
  let mut edits := 0
  for now in [0,1] do
    let s := if now == 0 then Style.lazy else .eager
    for mask in [:8] do
      let path := s!"{dir}/plt-{now}-{mask}.so"
      let b ← IO.FS.readBinFile path
      let ss ← IO.ofExcept (sections b false)
      let dyn ← IO.ofExcept (find ss ".dynamic" 6)
      let plt ← IO.ofExcept (find ss ".plt" (if mask.testBit 0 then 8 else 1))
      let got ← IO.ofExcept (find ss ".got.plt" (if mask.testBit 1 then 8 else 1))
      let rel ← IO.ofExcept (find ss ".rela.plt" (if mask.testBit 2 then 8 else 4))
      unless plt.size == headerSize s+2*stride s && got.size == 40 && rel.size == 48 do
        throw (IO.userError "wrong output sizes")
      let sec := fun i =>
        let row := [plt,got,rel][i]?.getD plt
        Scratch.Section.mk row.off row.size (row.kind == 8)
      let p : Scratch.Plan := ⟨0,1,2,sec,needs s 2⟩
      let v : Bases := ⟨plt.addr,plt.addr,got.addr,rel.addr⟩
      let (q,ok) := Variant.Plt.run p v s dyn.addr false [1,2] (2^64-1) b.size (fun _ => 0)
      let ws := p.live.map fun i => Write.mk (sec i).base (read q (sec i).base (sec i).size)
      unless ok && accept b ws do throw (IO.userError s!"retpoline mismatch {path}")
      for w in ws do
        for i in [w.offset,w.offset+w.bytes.length/2,w.offset+w.bytes.length-1] do
          if accept (b.set! i (b[i]! ^^^ 1)) ws then throw (IO.userError "accepted PLT edit")
          edits := edits+1
  unless edits == 72 do throw (IO.userError "missing retpoline edit tests")
  IO.println s!"Retpoline omission: 16 linked images, {edits} rejected changes"
