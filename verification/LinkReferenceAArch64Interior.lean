import LinkReferenceAArch64Dispatch
import LinkReferenceInterior
import LinkReferenceRiscVOptimize
import LinkReferenceArchDecode

/-! A site beyond B range of the dispatch area needs a local reservation.
Insert it at or before the test. Sequential entry skips the entire
reservation and direct entry still reaches the original instruction. -/
namespace LinkReference.AArch64.Interior
open Arch LinkObjects LinkPlan Relr.Elf

/-- An unrelocated ADRP has a page-relative base and an unknown
low consumer. Ordinary words have no displacement to preserve. -/
def rawDelta (w : Nat) : Option Int :=
  if w &&& 0x9f000000 == 0x90000000 then none
  else if w &&& 0x7c000000 == 0x14000000 then some (branchDelta w)
  else if w &&& 0x7e000000 == 0x36000000 then some (scaledDelta w 14)
  else if w &&& 0x7e000000 == 0x34000000 || w &&& 0xff000000 == 0x54000000 ||
      w &&& 0x3b000000 == 0x18000000 then some (scaledDelta w 19)
  else if w &&& 0x9f000000 == 0x10000000 then some (pageDelta w)
  else some 0

def safe (part : Part) (cut : Nat) :=
  Arch.Interior.words part fun pc w =>
    (rawDelta w).any (Arch.Interior.fixedDelta part.size cut pc)

/-- An edge from a to b forbids every cut in (min a b, max a b].
When the immediate cut is blocked, visit these intervals from right
to left. After leaving the original site, keep to the eight-byte
boundaries used by the input literal packer. The ordinary checks
still validate the proposed cut before installation. -/
def earlier (p : InputPlan) (part : Part) (r : Fixup) : Option Nat := do
  -- At an eight-byte cut even a literal island starts just 16
  -- bytes before the displaced input bytes.
  let first := r.offset+16 - Prefix.limit r
  let block := fun (xs : List (Nat × Nat)) (lo hi : Nat) =>
    if lo < hi && lo < r.offset && first ≤ hi then (hi,lo)::xs else xs
  let edge := fun xs a b => block xs (min a b) (max a b)
  let mut blocked ← Arch.Interior.foldWords part [] fun xs pc w => do
    let delta ← rawDelta w
    let dest := (pc : Int) + delta
    guard (0 ≤ dest && dest < ↑part.size)
    return edge xs pc dest.toNat
  for f in p.frames do
    if f.code == r.owner then blocked := block blocked f.first f.stop
  for t in p.rows do
    if t.owner == r.owner then blocked := block blocked t.offset (t.offset+t.width-1)
    for term in t.terms do
      if term.addend == 0 then continue
      let some d := term.winner p.job | continue
      if d.sectionId == r.owner && d.kind != 3 then
        blocked := edge blocked d.value (↑d.value + term.addend).toNat
  let mut cut := r.offset
  for (hi,lo) in blocked.mergeSort (fun a b => a.1 ≥ b.1) do
    if lo < cut && cut ≤ hi then cut := lo/8*8
  guard (first ≤ cut && cut < r.offset && 0 < cut)
  return cut

def insert (p : InputPlan) (r : Fixup) (edges : List (Nat × Nat)) : ResultOf InputPlan := do
  let some part := p.job.parts.find? (·.block.id == r.owner) | throw "missing AArch64 caller"
  let n := max 32 part.alignment
  let valid := fun cut =>
    let g : Arch.Interior.Gap := ⟨r.owner,cut,n⟩
    -- Earlier reservations and their callers must stay together.
    !p.rows.any (fun t => t.owner == r.owner && t.leading.isSome && cut ≤ t.offset) &&
      g.allowed p part && safe part cut
  let cut ← if valid r.offset then pure r.offset else do
    let some cut := earlier p part r | throw "unsafe AArch64 interior reservation"
    need (valid cut) "unsafe AArch64 interior reservation"
    pure cut
  let gap : Arch.Interior.Gap := ⟨r.owner,cut,n⟩
  let guardWord ← branch 5 n
  let q ← gap.reserve p [word r.owner cut guardWord]
  let parts := q.job.parts.map fun a =>
    if a.block.id == r.owner then {a with alignment := max 8 a.alignment} else a
  let job ← selectParts q.job.source.gc q.job.options .reference q.job.source.input parts q.job.absolute
  let rows := q.rows.map fun t =>
    if t.owner == r.owner && t.offset == r.offset+n then
      {t with leading := some ⟨(cut+n)/8*8,edges⟩} else t
  return {q with job,rows}

def reserve (p : InputPlan) : ResultOf InputPlan := do
  let edges := Returns.edges p.job p.rows
  let work := p.rows.indexed.filter fun x => conditional x.2.code && distant p.job x.2
  need (!work.isEmpty) "no distant conditional"
  let mut q := p
  for (i,_) in work.mergeSort (fun a b => a.2.offset ≤ b.2.offset) do
    let some r := q.rows[i]? | throw "lost AArch64 interior test"
    q ← insert q r edges
  return q

def prepare (p : InputPlan) : ResultOf InputPlan := do
  match Dispatch.prepare p with
  | .ok q =>
    -- A copied test has its private reservation ending at the test.
    -- Prefer an equally safe, smaller plan with no dispatch round trip.
    if q.rows.any (fun r => r.leadingEnd == some r.offset) then
      if let .ok near := reserve p then
        if RiscV.footprint near.job < RiscV.footprint q.job && near.finish.isOk then return near
    return q
  | .error reason =>
    let .ok q := reserve p | throw reason
    return q

end LinkReference.AArch64.Interior
