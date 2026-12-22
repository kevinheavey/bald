import LinkReferenceRiscVExpand

/-! A non-linking jump to an interior label cannot assume a scratch
register is dead. Relay it through the ends of executable inputs.
Each host appends a guard for sequential entry and a JAL x0. -/
namespace LinkReference.RiscV.Expand.Relay
open Arch LinkObjects LinkPlan Relr.Elf

def host (p : InputPlan) (l : Layout) (r : Fixup) (used : List Nat) : Option Part := Id.run do
  let src : Int := r.place p.job l
  let dest := branchTarget p.job r l
  let mut best := none
  let mut distance := (dest-src).natAbs
  for a in p.job.parts do
    let id := a.block.id
    if used.contains id || partPermissions a != 5 || a.zeroFill || a.size == 0 ||
        a.size % p.arch.ialign != 0 then continue
    let pc : Int := (atId l id).address + a.size + 4
    if !reachable (pc-src) || (dest-pc).natAbs ≥ distance ||
        decide (pc < dest) != decide (src < dest) then continue
    if !(Implicit.read a p.rows).any (fun edges => edges.all fun e =>
        decide (0 ≤ e.target ∧ e.target ≤ ↑a.size)) then continue
    best := some a
    distance := (dest-pc).natAbs
  return best

def chain (p : InputPlan) (first : Fixup) : Option InputPlan := do
  let mut q := p
  let mut r := first
  let mut used := [first.owner]
  for _ in [:p.job.parts.length] do
    let l := layout q.job
    if (control p.arch.ialign q.job r l).isOk then return q
    let a ← host q l r used
    let id := a.block.id
    let skip ← (jal 0 8).toOption
    let part := {a with
      size := a.size + 8,
      block.sites := word id a.size skip :: a.block.sites}
    let parts := q.job.parts.map fun t => if t.block.id == id then part else t
    let j := q.job
    let job ← (selectParts j.source.gc j.options .reference j.source.input parts j.absolute).toOption
    let via := {r with
      code := localBase+17, operand := none, islandOwner := some id,
      addend := ↑a.size+4, relax := false}
    let rows := q.rows.map fun t => if t.owner == r.owner && t.offset == r.offset then via else t
    -- The first JAL writes any requested link. Subsequent jumps must
    -- preserve that register even when the original JAL was a call.
    r := {r with owner := id, offset := a.size+4, original := 0x6f, relax := false}
    q := {q with job, rows := rows ++ [r]}
    used := id :: used
  none

/-- Try the farthest reachable input first. Growth and width changes
can still invalidate an edge. The caller checks the complete plan. -/
def place (p : InputPlan) : Option InputPlan := do
  let mut q := p
  let mut changed := false
  for r in p.rows do
    if r.code != 17 || (r.winner q.job).isNone || (control p.arch.ialign q.job r).isOk then continue
    q ← chain q r
    changed := true
  guard changed
  return q

end LinkReference.RiscV.Expand.Relay
