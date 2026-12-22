import LinkReferenceRiscVRelax

/-! Bounds shared by RV64 and LoongArch64 direct address loads. The
number of GOT entries can change, and removing the entire table can
change the section groups. Bound the two cases separately. -/
namespace LinkReference.Arch.GotReach
open LinkObjects LinkPlan

structure Band where
  early : Layout
  late : Layout

def band (j : Job) (rs : List Fixup) : Option Band := do
  let shrink := fun (p : Part) => if p.block.id == Got.owner j then 0
    else p.size - RiscV.room rs p.block.id
  let early := {j with parts := j.parts.map fun p => {p with size := shrink p}}
  guard (RiscV.boundedPlacement early j)
  return ⟨layout early, layout j⟩

/-- PCALAU12I drops the low twelve PC bits. Both it and AUIPC round
the target or displacement for a signed low immediate. Give the
signed 32-bit span two extra pages, including both endpoints. -/
def overlaps (first last low high : Nat) :=
  low ≤ last + (2^31 + 8192) && first ≤ high + (2^31 + 8192)

def Band.possible (b : Band) (r : Fixup) (id value : Nat) (absolute : Bool) :=
  let early := fun k => (atId b.early k).address
  let late := fun k => (atId b.late k).address
  let low := if absolute then value else early id
  let high := if absolute then value else late id + value
  overlaps (early r.owner) (late r.owner + r.offset) low high

/-- Test the graph without slot edges. A retained table is a root,
and adding slots to it only adds edges. A table that disappears
can change the roots, so check that case separately. Rebuild from
the live contributions in their current order, just as for a bypass. -/
def stableInputs (j : Job) : Bool := Id.run do
  if !j.source.gc then return true
  let ids := fun (ps : List Part) => ps.map (·.block.id)
  let .ok kept := Got.rebuild j [] true | return false
  if ids kept.parts != ids j.parts then return false
  if Got.named j then return true
  let .ok gone := Got.rebuild j [] false | return false
  return ids gone.parts == ids j.parts.dropLast

/-- Keep a candidate whenever we cannot establish both sets of
bounds. In particular do not infer anything about gp, x0, a moving
GOT symbol, a nonzero addend, or a change of live inputs. -/
def filter (rv : Bool) (j : Job) (rs candidates : List Fixup) : List Fixup := Id.run do
  if candidates.isEmpty || !j.parts.getLast?.any (·.block.id == Got.owner j) ||
      !stableInputs j then return candidates
  let some kept := band j rs | return candidates
  let some gone := band {j with parts := j.parts.dropLast} rs | return candidates
  return candidates.filter fun r => Id.run do
    if r.addend != 0 || (rv && !RiscV.ordinaryAddress j r) then return true
    let some d := r.winner j | return true
    let id := d.sectionId
    let fixed := j.absoluteIds.contains id
    if id == Got.owner j || !(fixed || j.parts.any (·.block.id == id)) then return true
    return kept.possible r id d.value fixed || gone.possible r id d.value fixed

end LinkReference.Arch.GotReach
