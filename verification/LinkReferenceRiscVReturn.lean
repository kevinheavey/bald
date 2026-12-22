import LinkReferenceArchFlow
import LinkReferenceRiscVStream
import LinkReferenceRiscVFields

/-! A returning call or untaken test can cross a contribution boundary.
After instruction edits keep the original successor reachable across
natural alignment padding. Never branch across an arbitrary script hole. -/
namespace LinkReference.RiscV.Returns
open Arch LinkObjects LinkPlan Relr.Elf

def writesLink (r : Fixup) :=
  if r.code == 17 then r.original / 128 % 32 != 0
  else (r.code == 18 || r.code == 19) && r.original / 2^39 % 32 != 0

def resumes (r : Fixup) := r.code == 16 || r.code == 44 || writesLink r

/-- A returning call or untaken test may precede ordinary instructions
in the same input. Stop at an unconditional jump without a link, an
environment transfer or a trap. C.JR and C.JALR differ in bit 12. -/
def fallsThrough (w : Nat) : Bool :=
  if w % 4 == 3 then
    w % 4096 != 0x6f && w % 32768 != 0x67 && w != 0x73 && w != 0x100073
  else
    let h := w % 65536
    h != 0 && h != 0x9002 && h &&& 0xe003 != 0xa001 && h &&& 0xf07f != 0x8002

def nextField (r : Fixup) :=
  r.code == 43 || ([20,23,24,25,26,27,28,46].contains r.code && fallsThrough r.original)

/-- The last possible continuation is independent of RELA order.
Only the instruction stream after it needs to be inspected. -/
def sequential (p : Part) (rs : List Fixup) : Bool :=
  let rows := rs.filter fun r => r.owner == p.block.id && resumes r
  match (rows.map fun r => r.offset+r.width).max? with
  | none => false
  | some start => Stream.all p rs start nextField (fun _ => fallsThrough)

def terminal (p : Part) (r : Fixup) :=
  p.block.id == r.owner && r.offset+r.width == p.size &&
    (r.code == 45 || ((r.code == 17 || r.code == 18 || r.code == 19) && !writesLink r))

/-- An extension can move a later input even if it has no relocations
itself. During ordinary relaxation a returning call or test can pass
control through several adjacent inputs. Stop at an explicit tail jump
or a break in the original sequence. -/
def edges (j : Job) (rs : List Fixup) (extended : Bool) : List (Nat × Nat) := Id.run do
  if !extended && !rs.any resumes then return []
  let mut paths := []
  let mut next := none
  for (a,b) in Flow.neighbours j do
    if Flow.adjacent a b && !rs.any (terminal a.part) &&
        (extended || sequential a.part rs ||
          (next == some a.part.block.id &&
            Stream.all a.part rs 0 nextField (fun _ => fallsThrough))) then
      paths := (a.part.block.id,b.part.block.id) :: paths
      next := some b.part.block.id
    else next := none
  return paths.reverse

def distance (align : Nat) (l : Layout) (pairs : List (Slot × Slot))
    (path : Nat × Nat) : ResultOf (Nat × Nat) := do
  let some (a,b) := pairs.find? (fun (a,b) =>
    a.part.block.id == path.1 && b.part.block.id == path.2) | throw "lost RV64 continuation"
  let start := (atId l path.1).address + a.part.size
  let stop := (atId l path.2).address
  if start == stop then return (path.1,0)
  need (start < stop && start % align == 0 && stop % align == 0 &&
    a.output.region.addr == b.output.region.addr &&
    Packing.roundTo (Flow.alignment a b) start == stop) "unreachable RV64 continuation"
  return (path.1,stop-start)

/-- C.NOP for two bytes, ADDI x0,x0,0 for four and a non-linking JAL
over larger gaps. The word in the gap belongs to the preceding input
but does not extend any of its symbol or unwind ranges. -/
def bridge (gaps : List (Nat × Nat)) (p : Part) : ResultOf Part := do
  let some n := gaps.lookup p.block.id | return p
  if n == 0 then return p
  if n == 2 then
    return {p with
      size := p.size+2, block.sites := half p.block.id p.size 1 ++ p.block.sites}
  need (4 ≤ n) "invalid RV64 continuation gap"
  let inst ← if n == 4 then pure 0x13 else jal 0 n
  return {p with
    size := p.size+4, block.sites := word p.block.id p.size inst :: p.block.sites}

def complete (align : Nat) (paths : List (Nat × Nat)) (j : Job) (l : Layout) : ResultOf Job := do
  if paths.isEmpty then return j
  let gaps ← paths.mapM (distance align l (Flow.neighbours j))
  let parts ← j.parts.mapM (bridge gaps)
  let out := {j with parts,source.blocks := parts.map Part.block}
  need (decide (layout out = layout j)) "RV64 continuation moved an input"
  return out

/-- A shorter call can separate inputs pinned at specific addresses.
Reject that assignment while the other widths are still available.
Bridge bytes fill pre-existing gaps outside the width objective. -/
def feasible (align : Nat) (j : Job) (rs : List Fixup) (out : Job) : ResultOf Unit := do
  let paths := edges j rs false
  if paths.isEmpty then return ()
  let _ ← complete align paths out (layout out)
  return ()

def protect (p q : InputPlan) (extended : Bool) : InputPlan := Id.run do
  let paths := edges p.job p.rows extended
  if paths.isEmpty then return q
  let base := q.arch
  let relocate := fun j rs => do
    let k ← base.relocate j rs
    complete base.ialign paths k (layout k)
  return {q with arch := {q.arch with continuations := paths,relocate}}

end LinkReference.RiscV.Returns
