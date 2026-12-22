import LinkReferenceInterior
import LinkReferenceRiscVIsland

/-! A fixed displacement or unwind range can forbid inline growth while
both ends of the input are too far away. Look for an instruction boundary
just outside the protected interval and put a guarded transfer there. -/
namespace LinkReference.RiscV.Expand.Interior
open Arch LinkObjects LinkPlan Relr.Elf

def insert (p : InputPlan) (part : Part) (edges : List Implicit.Edge)
    (slot : Island.Slot) (cut : Nat) : Option InputPlan := do
  let r := slot.site
  let id := part.block.id
  guard (slot.transfer.owner == id && (id == r.owner || r.code == 17))
  let gap : Arch.Interior.Gap := ⟨id,cut,slot.size⟩
  let off := gap.move r.owner r.offset
  let row := {r with
    offset := off, operand := none,
    addend := (↑(atId (layout p.job) id).address : Int) + ↑cut + 4, relax := false}
  guard ((if callable r then call p.arch.ialign p.job row else control p.arch.ialign p.job row).isOk)
  guard (gap.allowed p part && cut % p.arch.ialign == 0)
  guard (edges.all fun e => unchanged (gap.move id) part.size e.start e.delta)
  guard (Stream.scan part p.rows 0 cut (fun _ => true) (fun _ _ => true))
  let skip ← (jal 0 slot.size).toOption
  let jump := {gap.row p.job slot.transfer with offset := cut+4}
  let fill := (List.range ((slot.size-4-jump.width)/4)).map fun n =>
    word id (cut+4+jump.width+n*4) 0x13
  let q ← (gap.reserve p (word id cut skip :: fill)).toOption
  let branch := {row with
    code := localBase+r.code, addend := ↑cut+4,
    islandOwner := if r.owner == id then none else some id}
  -- The host can precede the caller. Recheck the hop after growing it.
  if r.owner != id then
    let l := layout q.job
    guard (control q.arch.ialign q.job (localTransfer branch l) l).isOk
  let rows := q.rows.map fun t => if t.owner == r.owner && t.offset == off then branch else t
  return {q with rows := rows ++ [jump]}

def place (p : InputPlan) (cs : List Change) : Option InputPlan := do
  let mut q := p
  for c in cs do
    let some i := p.rows.findIdx? (fun r => r.owner == c.site.owner && r.offset == c.site.offset)
      | none
    let r ← q.rows[i]?
    let part ← q.job.parts.find? (·.block.id == r.owner)
    let edges ← Implicit.read part q.rows
    let slot ← (Island.slot q {c with site := r}).toOption
    let ends := edges.flatMap fun e => [e.start,e.start+4,e.target.toNat,e.target.toNat+4]
    let frames := (q.frames.filter (·.code == r.owner)).flatMap fun f => [f.first,f.stop+4]
    let cuts := [r.offset,r.offset+r.width] ++ ends ++ frames
    q ← cuts.eraseDups.findSome? (insert q part edges slot)
  return q

end LinkReference.RiscV.Expand.Interior
