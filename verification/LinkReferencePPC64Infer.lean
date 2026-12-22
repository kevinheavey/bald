import LinkReferencePPC64Setup

/-! Infer candidate addresses before re-encoding each PowerPC instruction.
A local branch observes the local entry. Function pointers and address
pairs observe the global entry. -/
namespace LinkReference.Arch.Infer
open LinkObjects LinkPlan Relr.Elf Relr.Elf.Objects PPC64

private def lowOperand (v : View) (rs : List Fixup) (r : Fixup) : Option (Nat × Bool) := do
  let rows := rs.filter fun x =>
    x.owner == r.owner && r.offset < x.offset && x.key == r.key &&
    (if r.code == 252 then
      x.code == 250 && x.addend - x.offset == r.addend - r.offset
    else if r.code == 50 then (x.code == 48 || x.code == 64) && x.addend == r.addend
    else (x.code == 4 || x.code == 57) && x.addend == r.addend)
  let lo :: _ := rows.mergeSort (fun a b => a.offset ≤ b.offset) | none
  return (← v.read (← v.pc lo) 2,ds lo.code)

def power (v : View) (j : Job) (rs : List Fixup) (r : Fixup) (pc : Nat) : Option Int := do
  let w ← v.read pc (min r.width 4)
  if control r.code then
    return ↑pc + branchDelta r.code w - ↑(← (skip j r).toOption)
  if r.code == BranchStub.body || r.code == BranchStub.save then
    let a := pc + if r.code == BranchStub.save then 4 else 0
    return ↑(BranchStub.powerTarget (← v.read a 4) (← v.read (a+4) 4)
      (← v.read (a+12) 4) (← v.read (a+16) 4))
  if r.code == 1 then return w
  if r.code == 26 then return ↑pc + signed w 4294967296
  if r.code == 38 || r.code == 51 then return ↑(← v.read pc 8)
  if r.code == 44 then return ↑pc + signed (← v.read pc 8) (2^64)
  if r.code == 132 then return ↑pc + prefixDelta w (← v.read (pc+4) 4)
  if r.code == 252 || r.code == 6 then
    let (lo,isDS) ← lowOperand v rs r
    return (if r.code == 252 then (pc : Int) else 0) + halves w lo isDS
  if tocRelative r.code then
    let d ← LinkResolve.lookup j.source.input tocKey
    let origin := (← v.known.lookup d.sectionId) + d.value
    if r.code == 50 then
      let (lo,isDS) ← lowOperand v rs r
      return ↑origin + halves (w%65536) lo isDS
    if r.code == 47 || r.code == 63 then
      return ↑origin + signed (if ds r.code then w/4*4 else w) 65536
  none

/-- Some linkers bypass a static .toc pointer by turning its LD
into ADDI. Require a matching ADDIS and an actual address relocation
at the referenced table word. Its contents are checked independently. -/
private def bypass (v : View) (p : InputPlan) (lo : Fixup) : Option (Fixup × Fixup) := do
  guard (lo.code == 64 && lo.original/67108864 == 58 && lo.original%4 == 0)
  guard ((← v.read (← v.pc lo) 4)/67108864 == 14)
  let reg := lo.original/65536%32
  let [hi] := p.rows.filter (fun r =>
    r.owner == lo.owner && r.code == 50 && r.key == lo.key && r.offset < lo.offset &&
    r.addend == lo.addend && r.original/67108864 == 15 && r.original/65536%32 == 2 &&
    reg != 0 && r.original/2097152%32 == reg) | none
  let d ← lo.winner p.job
  guard (p.job.parts.any fun q => q.block.id == d.sectionId && q.name == LinkReserved.ascii ".toc")
  let slot ← p.rows.find? fun r => r.owner == d.sectionId && r.code == 38 &&
    (r.offset : Int) == ↑d.value + lo.addend && r.offset%8 == 0 && r.key.isSome
  let target := fun (r : Fixup) => {r with operand := slot.operand, addend := slot.addend}
  return (target hi,{target lo with code := 48,original := 14*67108864 + lo.original%67108864})

def powerShape (v : View) (p : InputPlan) : InputPlan := Id.run do
  let p := PowerSetup.shape v p
  let changed := (p.rows.filterMap (bypass v p)).flatMap fun (hi,lo) => [hi,lo]
  if changed.isEmpty then return p
  return {p with rows := p.rows.map fun r =>
    (changed.find? fun x => x.owner == r.owner && x.offset == r.offset).getD r}

/-- A bypassed .toc contribution may have no remaining incoming
references. Probe the first aligned table position after the header.
The load map and every byte of the proposed table must still match. -/
def powerTable (v : View) (p : InputPlan) : Option (Nat × Nat) := do
  guard (p.arch.machine == 21 && p.rows.any (fun r => r.code == 48 && r.width == 4))
  let [table] := p.job.parts.filter (·.name == LinkReserved.ascii ".toc") | none
  guard ((v.known.lookup table.block.id).isNone)
  guard (p.job.parts.any (·.block.id == Got.owner p.job))
  let next := (← v.known.lookup (Got.owner p.job)) + 8
  let k := max 1 table.alignment
  return (table.block.id,(next + k - 1)/k*k)

/-- Both a hidden local .TOC. (LLD) and a default local .TOC. (Bald)
identify the first GOT word plus the ABI bias. -/
def powerSymbols (out : FileInfo) : FileInfo :=
  {out with symbols := out.symbols.map fun s =>
    if s.name == tocName && s.binding == 0 && s.other == 2 then {s with other := 0} else s}

end LinkReference.Arch.Infer
