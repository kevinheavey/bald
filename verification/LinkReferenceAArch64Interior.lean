import LinkReferenceAArch64Dispatch
import LinkReferenceInterior
import LinkReferenceRiscVOptimize
import LinkReferenceArchDecode

/-! A site beyond B range of the dispatch area needs a local reservation.
Insert it immediately before the test. Sequential entry skips the entire
reservation and direct entry still reaches the original instruction. -/
namespace LinkReference.AArch64.Interior
open Arch LinkObjects LinkPlan Relr.Elf

/-- No unrelocated PC-relative instruction may cross the cut. An
ADRP has a page-relative base and an unknown low consumer. -/
def safeWord (cut pc w : Nat) : Bool := Id.run do
  if w &&& 0x9f000000 == 0x90000000 then return false
  let d := if w &&& 0x7c000000 == 0x14000000 then branchDelta w
    else if w &&& 0x7e000000 == 0x36000000 then scaledDelta w 14
    else if w &&& 0x7e000000 == 0x34000000 || w &&& 0xff000000 == 0x54000000 ||
        w &&& 0x3b000000 == 0x18000000 then scaledDelta w 19
    else if w &&& 0x9f000000 == 0x10000000 then pageDelta w
    else 0
  return decide (pc < cut) == decide (↑pc + d < ↑cut)

def safe (part : Part) (cut : Nat) : Bool := Id.run do
  let mut bytes := 0
  let mut count := 0
  for s in part.block.sites do
    if s.kind == .literal then
      if s.offset%4 != count then return false
      bytes := bytes + s.addend.toNat*256^count
      count := count+1
      if count == 4 then
        if !safeWord cut (s.offset-3) bytes then return false
        count := 0
        bytes := 0
    else if s.kind == .abs64 && s.key.isNone then
      let w := Literals.unpack s.addend
      if !safeWord cut s.offset (w%2^32) || !safeWord cut (s.offset+4) (w/2^32) then return false
    else if s.kind != .abs32 || s.key.isSome || !safeWord cut s.offset s.addend.toNat then
      return false
  return count == 0

def insert (p : InputPlan) (r : Fixup) (edges : List (Nat × Nat)) : ResultOf InputPlan := do
  let some part := p.job.parts.find? (·.block.id == r.owner) | throw "missing AArch64 caller"
  let n := max 32 part.alignment
  let gap : Arch.Interior.Gap := ⟨r.owner,r.offset,n⟩
  need (gap.allowed p part && safe part r.offset) "unsafe AArch64 interior reservation"
  let guardWord ← branch 5 n
  let q ← gap.reserve p [word r.owner r.offset guardWord]
  let parts := q.job.parts.map fun a =>
    if a.block.id == r.owner then {a with alignment := max 8 a.alignment} else a
  let job ← selectParts q.job.source.gc q.job.options .reference q.job.source.input parts q.job.absolute
  let rows := q.rows.map fun t =>
    if t.owner == r.owner && t.offset == r.offset+n then
      {t with leading := some ⟨t.offset/8*8,edges⟩} else t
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
