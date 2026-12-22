import LinkReferenceRiscVInterior

/-! A non-linking jump to an interior label cannot assume a scratch
register is dead. Relay it through executable input boundaries or
checked cuts in the same input. Each relay consists of a guard for
sequential entry and a JAL x0. -/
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

/-- Account for the new bytes on the high side of the cut. Require
at least a quarter of a MiB of progress, including alignment fill. -/
def advances (pc dest cut size : Nat) :=
  decide (pc + size + 2^18 ≤ cut ∧ cut + 4 < dest ∧ cut + 4 < pc + 2^20 ∨
    dest < cut ∧ cut + 4 + 2^18 ≤ pc ∧ pc + size ≤ cut + 4 + 2^20)

/-- A long jump within one contribution has no intervening input
boundaries. Try several packed-word boundaries, leaving room for
other relays in either direction. The interior scanner still checks
the instruction boundary and every fixed displacement and range. -/
def within (p : InputPlan) (first : Fixup) : Option InputPlan := do
  let mut q := p
  let mut r := first
  let original ← p.job.parts.find? (·.block.id == first.owner)
  for _ in [:original.size / 2^18 + 1] do
    if (control p.arch.ialign q.job r).isOk then return q
    let d ← r.winner q.job
    guard (d.sectionId == r.owner)
    let part ← q.job.parts.find? (·.block.id == r.owner)
    let target := (d.value : Int) + r.addend
    guard (0 ≤ target && target ≤ ↑part.size)
    let slot ← (Island.forTransfer q r .jump).toOption
    let edges ← Implicit.read part q.rows
    let dest := target.toNat
    let cuts := [2^20 - 4096, 3*2^18, 2^19].map fun n =>
      let pos := if r.offset < dest then r.offset + n else r.offset + slot.size - n
      pos / 8 * 8
    let good := cuts.filter fun cut => advances r.offset dest cut slot.size
    q ← good.findSome? (Interior.insert q part edges slot)
    r ← q.rows.getLast?
  none

/-- Try the farthest reachable input first. Growth and width changes
can still invalidate an edge. The caller checks the complete plan. -/
def place (p : InputPlan) : Option InputPlan := do
  let mut q := p
  let mut changed := false
  -- Interior reservations move the rows but preserve their list
  -- positions. Read each remaining site at its updated offset.
  for original in p.rows, i in [:p.rows.length] do
    if original.code != 17 then continue
    let r ← if changed then q.rows[i]? else some original
    if (r.winner q.job).isNone || (control p.arch.ialign q.job r).isOk then continue
    q ← chain q r <|> within q r
    changed := true
  guard changed
  return q

end LinkReference.RiscV.Expand.Relay
