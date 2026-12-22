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

/-- Sample offsets in units of one packed literal. -/
def samples (left right : Nat) (forward : Bool) :=
  let span := right-left
  let steps := [0,1,2,512,span/2,span].filter (· ≤ span)
  steps.eraseDups.map fun n => (if forward then right-n else left+n)*8

/-- A host can straddle the signed JAL boundary. Sample packed
boundaries from the reachable interval, including its two extremes.
A guard precedes each target, so a forward cut must leave four bytes
for the guard and two bytes to the exclusive upper endpoint. -/
def cuts (pc base size : Nat) (forward : Bool) : List Nat :=
  let low := max (base+1) (if forward then pc + 2^18 else pc - 2^20)
  let high := min (base+size-1) (if forward then pc + 2^20 - 6 else pc - 2^18)
  let left := (low-base+7)/8
  let right := (high-base)/8
  if high < low || right < left then [] else samples left right forward

def remaining (p : InputPlan) (r : Fixup) :=
  let l := layout p.job
  (branchTarget p.job r l - r.place p.job l).natAbs

structure Step (distance : Nat) where
  plan : InputPlan
  tail : Fixup
  closer : remaining plan tail + 2^18 ≤ distance

/-- A cut in another input can move either endpoint through arbitrary
alignment. Measure progress on the rebuilt layout, before relaxation. -/
def across (p : InputPlan) (r : Fixup) : Option (Step (remaining p r)) := do
  let l := layout p.job
  let pc := r.place p.job l
  let dest := branchTarget p.job r l
  let forward := decide (↑pc < dest)
  let base := fun a : Part => (atId l a.block.id).address
  let parts := p.job.parts.mergeSort fun a b =>
    if forward then base a ≥ base b else base a ≤ base b
  parts.findSome? fun a => do
    guard (partPermissions a == 5 && !a.zeroFill)
    let sites := (cuts pc (base a) a.size forward).filter fun cut =>
      let entry : Int := (base a + cut + 4 : Nat)
      decide (if forward then entry < dest else dest < entry)
    guard (!sites.isEmpty)
    let slot ← (Island.forTransfer p {r with owner := a.block.id} .jump).toOption
    guard (slot.size < 2^20)
    let edges ← Implicit.read a p.rows
    sites.findSome? fun cut => do
      let q ← Interior.insert p a edges {slot with site := r} cut
      let tail ← q.rows.getLast?
      if closer : remaining q tail + 2^18 ≤ (dest-pc).natAbs then
        return ⟨q,tail,closer⟩
      none

/-- Alternate interior cuts with ordinary edge relays. Each new cut
reduces the remaining distance by at least a quarter of a MiB. -/
def crossing (p : InputPlan) (r : Fixup) : Option InputPlan :=
  match across p r with
  | none => none
  | some s =>
    match chain s.plan s.tail with
    | some out => some out
    | none => crossing s.plan s.tail
termination_by remaining p r / 2^18
decreasing_by
  have := s.closer
  omega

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
    q ← chain q r <|> within q r <|> crossing q r
    changed := true
  guard changed
  return q

end LinkReference.RiscV.Expand.Relay
