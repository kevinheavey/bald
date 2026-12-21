import LinkReferenceBoundaries

/-! A physical copy can satisfy several read-only mergeable inputs.
Keep the original symbol keys, definition offsets and relocation bases.
Only identical literal writes can disappear from the physical plan. -/
namespace LinkReference.Sharing
open LinkObjects LinkPlan LinkLayout LinkResolve Relr.Elf

def eligible (p : Part) :=
  p.flags &&& 16 != 0 && p.flags &&& 7 == 2 && !p.zeroFill && !p.block.unwind &&
  p.stride > 0 && p.size > 0 && p.size % p.stride == 0 &&
  p.block.sites.all fun a => a.kind == .literal && a.key.isNone

/-- GCC can qualify a read-only string section with its function
name. External linkers can collect these in the same .rodata. -/
def family (p : Part) :=
  if (LinkReserved.ascii ".rodata.").isPrefixOf p.name then LinkReserved.ascii ".rodata"
  else p.name

def compatible (p q : Part) :=
  eligible p && eligible q && family p == family q && p.flags == q.flags && p.stride == q.stride

/-- Two smaller inputs can overlap inside a larger host without
one containing the other. They must overlap at the same entity
boundary and at the same relative offset in both coordinates. -/
def shared (l : Layout) (p q : Part) :=
  let a := atId l p.block.id
  let b := atId l q.block.id
  compatible p q && a.address < b.address + q.size && b.address < a.address + p.size &&
    a.address + b.file == b.address + a.file && a.address % p.stride == b.address % q.stride

structure Alias where
  part : Part
  host : Part
  shift : Nat

def Alias.base (a : Alias) (l : Layout) : Base :=
  let b := atId l a.host.block.id
  ⟨a.part.block.id,b.address + a.shift,b.file + a.shift⟩

/-- Advance through the host once, testing only offsets that meet
the entity width and the input's alignment. -/
private def search (needle : List Int) (step : Nat) : Nat → Nat → List Int → Option Nat
  | 0, _, _ => none
  | n+1, pos, data =>
    if needle.isPrefixOf data then some pos else search needle step n (pos+step) (data.drop step)

private def candidate (actual : Option Layout) (p q : Part) : Option (Part × Nat) := do
  guard (p.size ≤ q.size && compatible p q)
  let small := p.block.sites.map Site.addend
  let large := q.block.sites.map Site.addend
  let shift ← match actual with
    | some l => do
      let a := atId l p.block.id
      let b := atId l q.block.id
      guard (shared l p q && b.address ≤ a.address && a.address + p.size ≤ b.address + q.size)
      let offset := a.address - b.address
      guard (small.isPrefixOf (large.drop offset))
      pure offset
    | none => do
      let alignment := max 1 p.alignment
      guard (max 1 q.alignment % alignment == 0)
      let step := Nat.lcm p.stride alignment
      search small step ((q.size-p.size)/step+1) 0 large
  return (q,shift)

def collect (actual : Option Layout) : List Part → List Part → List Alias → List Alias
  | [], _, found => found.reverse
  | p :: ps, kept, found =>
    match kept.findSome? (candidate actual p) with
    | some (q,shift) => collect actual ps kept (⟨p,q,shift⟩ :: found)
    | none => collect actual ps (p :: kept) found

/-- Consider larger contributions first, breaking ties by alignment,
then input order. A host cannot itself become an alias later.
During audit, accept the producer's choice to leave a copy separate. -/
def aliases (j : Job) (actual : Option Layout := none) : List Alias :=
  if j.options.script.isSome then [] else
  let pinned := j.options.hints.map Prod.fst
  let ps := (j.parts.filter fun p => eligible p && !pinned.contains p.block.id).mergeSort fun p q =>
    p.size > q.size || (p.size == q.size && p.alignment ≥ q.alignment)
  collect actual ps [] []

/-- Archive extraction, group selection and GC have already finished.
Retain all definitions in the resolver, including those on omitted
copies. Only the writes for the redundant copies are absent. -/
def physical (j : Job) (xs : List Alias) : Job :=
  let ids := xs.map (·.part.block.id)
  let ps := j.parts.filter fun p => !ids.contains p.block.id
  { j with parts := ps, source := { j.source with blocks := ps.map Part.block, gc := false } }

/-- Compare the actual planned bytes, including every caller's target
and addend, with the physical writes. This check is independent of the
algorithm that picked the aliases. -/
def Preserves (j : Job) (xs : List Alias) (l : Layout) :=
  covered j.source l = true ∧
  j.parts.Pairwise (fun p q => Apart l p q ∨ shared l p q = true) ∧
  ∀ f ∈ plan j.source l (oracle j.source.input),
    f ∈ plan (physical j xs).source l (oracle j.source.input)

instance (j : Job) (xs : List Alias) (l : Layout) : Decidable (Preserves j xs l) := by
  unfold Preserves
  infer_instance

def Housed (j : Job) (l : Layout) (ps : List Program) :=
  ∀ p ∈ j.parts, ∃ h ∈ ps, Houses p (atId l p.block.id) h

instance (j : Job) (l : Layout) (ps : List Program) : Decidable (Housed j l ps) := by
  unfold Housed
  infer_instance

def Verified (j : Job) (xs : List Alias) (l : Layout) (b : ByteArray) :=
  Preserves j xs l ∧ Housed j l (loads b) ∧ Implements (physical j xs) l b

def verify (j : Job) (xs : List Alias) (l : Layout) (b : ByteArray) :=
  decide (Preserves j xs l) && decide (Housed j l (loads b)) && verifyAt (physical j xs) l b

def accept (j : Job) (l : Layout) (b : ByteArray) :=
  let xs := aliases j (some l)
  if xs.isEmpty then verifyAt j l b else verify j xs l b

def audit := Boundaries.auditWith accept

end LinkReference.Sharing
