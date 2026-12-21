import LinkReferenceAArch64Prefix

/-! A TBZ in the middle of a long input may reach neither end.
Send control to the original test with a register-preserving B.
The instruction after the test returns to the original fallthrough.
This keeps even unrelocated PC-relative references within the input. -/
namespace LinkReference.AArch64.Dispatch
open Arch LinkObjects LinkPlan Relr.Elf

def transfer (owner site test : Nat) : ResultOf (List Site) := do
  let entry ← branch 5 ((test : Int)-site)
  let back ← branch 5 ((site : Int)-test)
  return [word owner site entry,word owner (test+4) back]

/-- Each test gets eight bytes after a private 24-byte guarded island.
The common guard at zero still skips the entire aligned reservation.
Work in the original coordinates on each attempt. -/
def space (before : List Fixup) (owners : List Nat) (p : Part) : Option Prefix.Space := do
  let s ← Prefix.space before p
  if !owners.contains p.block.id then return s
  let k := max 8 p.alignment
  return {s with amount := (4+32*s.offsets.length+k-1)/k*k}

def retest (r : Fixup) (stop index : Nat) : ResultOf (Fixup × List Site) := do
  let test := stop - (32*index+8)
  need (28 ≤ test && test % 8 == 0 && test+8 ≤ stop && stop ≤ r.offset)
    "insufficient AArch64 test reservation"
  let sites ← transfer r.owner r.offset test
  return ({r with offset := test, leading := r.leading.map fun a => {a with stop := test}},sites)

def route (rows : List Fixup) (owners : List Nat) (slot : Nat × Fixup) :
    ResultOf (Fixup × List Site) := do
  let r := slot.2
  let some stop := r.leadingEnd | return (r,[])
  if !owners.contains r.owner then return (r,[])
  let prior := (rows.take slot.1).filter fun q => q.owner == r.owner && q.leadingEnd.isSome
  retest r stop prior.length

def dispatch (p : InputPlan) (owners : List Nat) : ResultOf InputPlan := do
  let pairs ← p.rows.indexed.mapM (route p.rows owners)
  let job ← install p.job (pairs.flatMap Prod.snd)
  return {p with job, rows := pairs.map Prod.fst}

private def original (r : Fixup) : Option Fixup := do
  let stop ← r.leadingEnd
  return {r with offset := r.offset-stop,leading := none}

/-- Keep the cheaper shared leading plan whenever all of its tests
can reach. A private island cannot move a different test out of
range within a contribution because all tests there move together. -/
def prepare (p : InputPlan) : ResultOf InputPlan := do
  let q ← Prefix.prepare p
  if !q.rows.any (·.leadingEnd.isSome) then return q
  let .ok (_,vs) := extend q.rows q.job q.rows | return q
  let missed := q.rows.filter fun r => r.leadingEnd.isSome && Prefix.misses [] vs r
  if missed.isEmpty then return q
  let owners := missed.map Fixup.owner
  let slots := p.job.parts.filterMap (space (q.rows.filterMap original) owners)
  dispatch (← Prefix.resize p slots) owners

end LinkReference.AArch64.Dispatch
