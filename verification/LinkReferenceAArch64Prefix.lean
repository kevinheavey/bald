import LinkReferenceAArch64Islands

/-! Guarded islands before long AArch64 contributions. Move the entire
input by a multiple of its alignment. Never insert bytes between two
original instructions, which could contain an unrelocated displacement. -/
namespace LinkReference.AArch64.Prefix
open Arch LinkObjects LinkResolve LinkPlan Relr.Elf

structure Space where
  owner : Nat
  amount : Nat
  offsets : List Nat

def limit (r : Fixup) := 2^(bits r.code+1)

/-- Reserve 24 bytes per distinct target, enough for the guard, a
possible alignment word and a literal veneer. The first word skips
the whole reservation, even if some bodies only need one B. -/
def space (rs : List Fixup) (p : Part) : Option Space := do
  let rows := rs.filter (·.owner == p.block.id)
  guard (!rows.isEmpty)
  let keys := (rows.map (fun r => (r.key,r.addend))).eraseDups
  let k := max 8 p.alignment
  let amount := (4 + 24 * keys.length + k - 1) / k * k
  return ⟨p.block.id,amount,rows.map Fixup.offset⟩

def available (slots : List Space) (owner : Nat) := slots.find? (·.owner == owner)

def shift (slots : List Space) (owner : Nat) :=
  ((available slots owner).map Space.amount).getD 0

def update (slots : List Space) (o : Object) : Object :=
  {o with defs := o.defs.map fun d => {d with value := shift slots d.sectionId + d.value}}

def skip (s : Space) := word s.owner 0 (0x14000000 + s.amount / 4)

def movePart (slots : List Space) (p : Part) : Part := Id.run do
  let block := {p.block with object := update slots p.block.object}
  let some s := available slots p.block.id | return {p with block}
  let sites := skip s :: block.sites.map fun a => {a with offset := s.amount+a.offset}
  let labels := p.labels.map fun sym => {sym with value := s.amount + sym.value}
  return {p with size := s.amount+p.size, alignment := max 8 p.alignment,
                 labels, block := {block with sites}}

def moveFixup (slots : List Space) (r : Fixup) (edges : List (Nat × Nat) := []) : Fixup :=
  let leading := (available slots r.owner).bind fun s =>
    if s.offsets.contains r.offset then some (Leading.mk s.amount edges) else none
  {r with offset := shift slots r.owner + r.offset, leading}

/-- Process the tightest leading branches first. A shared destination
takes the minimum slack of all its callers. The remaining relocations
retain their original order. -/
def order (rs : List Fixup) :=
  let work := rs.partition (·.leadingEnd.isSome)
  let room := fun (r : Fixup) => limit r - (r.offset - r.leadingEnd.getD 0)
  work.1.mergeSort (fun a b => room a ≤ room b) ++ work.2

def resize (p : InputPlan) (slots : List Space) : ResultOf InputPlan := do
  let j := p.job
  if slots.isEmpty then return p
  need (slots.all fun s => s.amount % 8 == 0 && s.amount < 134217728)
    "leading islands exceed guard range"
  let input := {j.source.input with regular := j.source.input.regular.map (update slots)}
  let placed ← selectParts j.source.gc j.options .reference input
    (j.parts.map (movePart slots)) j.absolute
  let edges := Returns.edges j p.rows
  return {p with job := placed, rows := order (p.rows.map fun r => moveFixup slots r edges)}

def misses (slots : List Space) (vs : List Veneer) (r : Fixup) : Bool := Id.run do
  let moved := moveFixup slots r
  let some a := stub vs moved | return false
  return !(scaled r.original (bits r.code) (↑a.offset - moved.offset)).isOk

/-- A previous island can consume the last reachable position. Use the
actual body offsets, retry from the original coordinates and move each
failing site to the front at most once. If other relocation choices
need to change, leave them to the full backend, including GOT retry. -/
def plan (p : InputPlan) (before pending : List Fixup) : ResultOf InputPlan := do
  let slots := p.job.parts.filterMap (space before)
  let trial ← resize p slots
  if pending.isEmpty then return trial
  let .ok (_,vs) := extend trial.rows trial.job trial.rows | return trial
  let work := pending.partition (misses slots vs)
  if _done : work.1.isEmpty then return trial
  plan p (work.1 ++ before) work.2
termination_by pending.length
decreasing_by
  simp only [work,List.partition_eq_filter_filter] at _done ⊢
  obtain ⟨r,h⟩ := List.exists_mem_of_ne_nil _ (mt List.isEmpty_iff.mpr _done)
  obtain ⟨member,far⟩ := List.mem_filter.mp h
  exact List.length_filter_lt_length_iff_exists.mpr ⟨r,member,by simpa [slots] using far⟩

def prepare (p : InputPlan) : ResultOf InputPlan :=
  let controls := p.rows.filter (fun r => control r.code)
  -- At most 24 bytes per body, plus initial instruction alignment.
  let possible := p.job.parts.any (fun part => partPermissions part == 5 &&
    part.size + 3 + 24 * controls.length ≥ 32768)
  if possible then plan p [] (controls.filter fun r => r.relax && conditional r.code)
  else pure p

end LinkReference.AArch64.Prefix
