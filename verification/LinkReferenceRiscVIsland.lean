import LinkReferenceRiscVExpand

/-! A raw PC-relative instruction can forbid inserting bytes within a
contribution. Put a guarded transfer outside it instead. The original
branch still tests its operands and writes any link register itself.
The body is a tail jump, so returning lands at the old fallthrough. -/
namespace LinkReference.RiscV.Expand.Island
open Arch LinkObjects LinkPlan Relr.Elf

structure Slot where
  site : Fixup
  first : Bool
  size : Nat
  transfer : Fixup

def forTransfer (p : InputPlan) (r : Fixup) (form : Form) : ResultOf Slot := do
  let some part := p.job.parts.find? (·.block.id == r.owner) | throw "missing island input"
  let transfer ← body p.job {r with code := 45} form
  let n := 4 + transfer.width
  return ⟨r,r.offset ≤ part.size-r.offset,n + needed n (max 4 part.alignment),transfer⟩

def slot (p : InputPlan) (c : Change) : ResultOf Slot :=
  let form := if c.transfer.code == Far.code then Form.absolute
    else if c.transfer.code == 18 then Form.pair else Form.jump
  forTransfer p c.site form

def total (slots : List Slot) (owner : Nat) (leading : Bool) :=
  ((slots.filter fun s => s.site.owner == owner && s.first == leading).map Slot.size).sum

def move (slots : List Slot) (owner x : Nat) := total slots owner true + x

def extend (j : Job) (slots : List Slot) : ResultOf Job := do
  let placed ← remap (move slots) j
  let parts := placed.parts.map fun p => {p with size := p.size + total slots p.block.id false}
  selectParts j.source.gc j.options .reference placed.source.input parts placed.absolute

def entry (p : InputPlan) (slots : List Slot) (r : Fixup) : ResultOf (List Fixup × List Site) := do
  let row := {r with offset := move slots r.owner r.offset}
  let matchesSite := fun (s : Slot) => s.site.owner == r.owner && s.site.offset == r.offset
  let some s := slots.find? matchesSite | return ([row],[])
  let some part := p.job.parts.find? (·.block.id == r.owner) | throw "missing island section"
  let prior := slots.takeWhile fun t => !matchesSite t
  let pos := total prior r.owner s.first + if s.first then 0 else move slots r.owner part.size
  let target := pos + 4
  need (pos % p.arch.ialign == 0) "unaligned RV64 branch island"
  let skip ← jal 0 s.size
  let branch := {row with code := localBase+r.code, operand := none, addend := target, relax := false}
  let jump := {s.transfer with offset := target}
  let fill := (List.range ((s.size-4-jump.width)/4)).map fun n =>
    word r.owner (target+jump.width+n*4) 0x13
  return ([branch,jump],word r.owner pos skip :: fill)

/-- A trailing body leaves every original address in its input alone.
Only a leading or interior body needs to round its length up to the
input alignment. Sequential successors are checked after placement. -/
def edge (p : InputPlan) (c : Change) : ResultOf Slot := do
  let s ← slot p c
  if s.first then
    -- Even moving the caller to the first byte after a leading
    -- reservation may leave its branch out of range. No subsequent
    -- relaxation can shorten the reservation itself.
    let trial := {s.site with offset := s.size, operand := none, addend := 4}
    let check := if callable trial then call p.arch.ialign p.job trial []
      else control p.arch.ialign p.job trial []
    if check.isOk then return s
  return {s with first := false, size := 4 + s.transfer.width}

def cheaper (p : InputPlan) (cs : List Change) : Bool :=
  (cs.mapM (edge p)).toOption.any fun slots =>
    decide ((slots.map Slot.size).sum < (cs.map Change.extra).sum)

def place (p : InputPlan) (cs : List Change) : ResultOf InputPlan := do
  let slots ← cs.mapM (edge p)
  let shifted ← extend p.job slots
  let pairs ← p.rows.mapM (entry p slots)
  let job ← install shifted (pairs.flatMap Prod.snd)
  return {p with job,rows := pairs.flatMap Prod.fst}

end LinkReference.RiscV.Expand.Island
