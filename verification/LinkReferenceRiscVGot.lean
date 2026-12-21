import LinkReferenceRiscVRelax

/-! RV64 GOT load relaxation. A full pair keeps its anchor and swaps
LD for ADDI. An absolute address can also use the existing x0 group
relaxation. Both RELAX hints are required even for a same-size edit. -/
namespace LinkReference.RiscV.GotRelax
open Arch LinkObjects LinkResolve LinkPlan

private def eligible (j : Job) (hi : Fixup) :=
  match hi.winner j with
  | none => hi.operand.any Ref.weak
  | some d =>
    if j.absoluteIds.contains d.sectionId then
      (baseChoice false j (layout j) (hi.destination j)).isSome
    else j.parts.any (·.block.id == d.sectionId)

/-- A single matched load must consume and overwrite the AUIPC result.
Do not change an independently addressable load or a shared anchor. -/
def pair (j : Job) (rs : List Fixup) (r : Fixup) : Option Fixup := do
  guard (r.relax && (r.code == 20 || r.code == 24))
  let off := if r.code == 20 then r.offset else r.offset-4
  let hi ← rs.find? (fun h => h.owner == r.owner && h.offset == off && h.code == 20)
  guard (hi.relax && hi.addend == 0 && hi.width == 4 && hi.original%128 == 0x17)
  let rd := hi.original/128%32
  guard (rd != 0 && rd != 3)
  let [lo] := rs.filter (anchored j hi) | none
  guard (lo.owner == hi.owner && lo.offset == off+4 && lo.code == 24 && lo.relax &&
    lo.addend == 0 && lo.width == 4 && lo.original%1048576 == 0x3003 + rd*32896)
  guard (r.offset == off || r.offset == lo.offset)
  guard (j.parts.any fun p => p.block.id == hi.owner && partPermissions p == 5)
  guard (!alternateEntry j rs lo.owner lo.offset && !pinned j rs hi && !pinned j rs lo)
  guard (eligible j hi)
  return hi

def convert (j : Job) (rs : List Fixup) (use : Fixup → Bool) (r : Fixup) : Fixup := Id.run do
  if r.code != 20 && r.code != 24 then return r
  let some hi := pair j rs r | return r
  if !use hi then return r
  if r.code == 20 then return {r with code := 23}
  return {r with original := 0x13 + hi.original/128%32*32896}

def rows (j : Job) (rs : List Fixup) (use : Fixup → Bool) :=
  if rs.any (·.code == 20) then rs.map (convert j rs use) else rs

/-- A direct pair may share a symbol with an indirect pair or a
GOT32_PCREL word. Keep a slot while any such user remains. -/
def direct (j : Job) (rs : List Fixup) (use : Fixup → Bool) : ResultOf (Job × List Fixup) := do
  if !rs.any (·.code == 20) then return (j,rs)
  let changed := rows j rs use
  let keys ← (changed.filter fun r => r.code == 20 || r.code == 41).mapM Fixup.gotKey
  let next ← Got.rebuild j keys false
  return (next,changed)

/-- If an optimistic plan fails, retain GOT entries for symbols out
of reach in the original layout. The solver checks the new layout. -/
def nearby (j : Job) (hi : Fixup) : Bool := Id.run do
  let some d := hi.winner j | return true
  if j.absoluteIds.contains d.sectionId then return true
  return (RiscV.pair hi.original 0 (hi.destination j - hi.place j)).toOption.isSome

def attempt (base : Backend) (j : Job) (rs : List Fixup) (use : Fixup → Bool) : ResultOf Job := do
  let (selected,changed) ← direct j rs use
  base.relocate selected changed

/-- A direct AUIPC pair is range-limited. Keep the indirect plan if
a target, relocation or script prevents using the shortened one. -/
def wrap (base : Backend) : Backend := {base with
  relocate := fun j rs =>
    if base.mayRelax && rs.any (·.code == 20) then
      match attempt base j rs (fun _ => true) with
      | .ok out => .ok out
      | .error _ =>
        match attempt base j rs (nearby j) with
        | .ok out => .ok out
        | .error _ => base.relocate j rs
    else base.relocate j rs}

end LinkReference.RiscV.GotRelax
