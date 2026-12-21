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

/-- The two ranges have the same end in memory and in the file.
This also permits a sequence of whole constants at the end of a
larger contribution. Strides and section alignments still apply. -/
def shared (l : Layout) (p q : Part) :=
  let a := atId l p.block.id
  let b := atId l q.block.id
  compatible p q && a.address + p.size == b.address + q.size &&
    a.file + p.size == b.file + q.size

structure Alias where
  part : Part
  host : Part

def Alias.shift (a : Alias) := a.host.size - a.part.size

def Alias.base (a : Alias) (l : Layout) : Base :=
  let b := atId l a.host.block.id
  ⟨a.part.block.id,b.address + a.shift,b.file + a.shift⟩

private def candidate (actual : Option Layout) (p q : Part) : Bool :=
  p.size ≤ q.size && compatible p q &&
    (match actual with
    | some l => shared l p q
    | none => p.name == q.name && (max 1 q.alignment) % (max 1 p.alignment) == 0 &&
        (q.size-p.size) % (max 1 p.alignment) == 0) &&
    p.block.sites.map Site.addend == (q.block.sites.drop (q.size-p.size)).map Site.addend

/-- Prefer the largest available host, breaking ties by alignment,
then input order. A host cannot itself become an alias later.
During audit, accept the producer's choice to leave a copy separate. -/
def aliases (j : Job) (actual : Option Layout := none) : List Alias := Id.run do
  if j.options.script.isSome then return []
  let ps := (j.parts.filter eligible).mergeSort fun p q =>
    p.size > q.size || (p.size == q.size && p.alignment ≥ q.alignment)
  let mut kept := []
  let mut result := []
  for p in ps do
    if let some q := kept.find? (candidate actual p) then
      result := ⟨p,q⟩ :: result
    else kept := p :: kept
  return result.reverse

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
