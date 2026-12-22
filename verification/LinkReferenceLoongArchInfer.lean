import LinkReferenceArchOffsets

/-! Decode LoongArch candidates at independent placements. These hints
only recover possible addresses and forms. The full rows, register
fields, padding and GOT entries are validated again by the encoder. -/
namespace LinkReference.Arch.Infer
open LinkObjects LinkPlan Relr.Elf LoongArch

def loong (v : View) (rs : List Fixup) (r : Fixup) (pc : Nat) : Option Int := do
  let w ← v.read pc (min 4 r.width)
  if r.code == BranchStub.body then
    return ↑(BranchStub.loongTarget w (← v.read (pc+4) 4) (← v.read (pc+8) 4) (← v.read (pc+12) 4))
  if r.code == 1 then return w
  if r.code == 2 then return ↑(← v.read pc 8)
  if r.code == 99 then return ↑pc + signed w (2^32)
  if r.code == 109 then return ↑pc + signed (← v.read pc 8) (2^64)
  if 64 ≤ r.code && r.code ≤ 66 then return ↑pc + branchDelta r.code w
  if isCall r.code then
    if r.width == 4 then return ↑pc + branchDelta 66 w
    return ↑pc + callDelta r.code w (← v.read (pc+4) 4)
  if r.code == 103 || (r.code == addrPair && r.width == 4) then return ↑pc + highValue w * 4
  if r.code == addrPair || r.code == gotPair then
    return pageAddress pc w (← v.read (pc+4) 4)
  if r.code == 71 || r.code == 75 || r.code == 67 then
    let lo ← rs.find? fun x => x.code == r.code+1 && x.owner == r.owner &&
      x.key == r.key && x.addend == r.addend && x.original/32%32 == r.original%32
    let inst ← v.read (← v.pc lo) 4
    if r.code == 67 then return highValue w*4096 + ↑(inst/1024%4096)
    return pageAddress pc w inst
  none

def loongShape (v : View) (p : InputPlan) : ResultOf InputPlan := do
  let observed := observedEdits v p
  let first ← RiscV.padding p.job p.rows observed
  let use := fun (r : Fixup) => Id.run do
    let some base := v.known.lookup r.owner | return false
    let pc := base + RiscV.shift first r.owner r.offset
    return (p.arch.mayRelax && r.relax && (v.read pc 4).any (·/33554432 == 12)) ||
      (v.read (pc+4) 4).any (·/4194304 == 11)
  let (j,rows) ← direct p.job p.rows use
  let placed ← RiscV.resize first j
  return {p with job := placed, rows := rows.map (RiscV.moveFixup j first)}

end LinkReference.Arch.Infer
