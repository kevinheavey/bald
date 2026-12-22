import LinkReferenceBoundaries
import Std.Data.HashSet.Lemmas

/-! A physical copy can satisfy several read-only mergeable inputs.
Keep the original symbol keys, definition offsets and relocation bases.
Only identical literal writes can disappear from the physical plan. -/
namespace LinkReference.Sharing
open LinkObjects LinkPlan LinkLayout LinkResolve Relr.Elf

/-- The last code unit of a string section is zero. -/
def terminated (p : Part) :=
  (p.block.sites.drop (p.size-p.stride)).all fun a => a.addend == 0

/-- Permission to pool also needs whole read-only units, literal bytes
and an order that no other section decides. -/
def eligible (p : Part) :=
  p.flags &&& 16 != 0 && p.flags &&& 7 == 2 && !p.zeroFill && !p.block.unwind &&
  p.stride > 0 && p.size > 0 && p.size % p.stride == 0 &&
  (p.block.sites.all fun a => a.kind == .literal && a.key.isNone) && p.flags &&& 0x480 == 0 &&
  (p.flags &&& 32 == 0 || terminated p)

/-- GCC can qualify a read-only string section with its function
name. External linkers can collect these in the same .rodata. -/
def family (p : Part) :=
  if (LinkReserved.ascii ".rodata.").isPrefixOf p.name then LinkReserved.ascii ".rodata"
  else p.name

def related (p q : Part) :=
  eligible p && eligible q && family p == family q && p.stride == q.stride

def compatible (p q : Part) := related p q && p.flags == q.flags

def zeroSite (id i : Nat) : Site := ⟨id,i,.literal,none,0,false⟩

def ZeroEntry (p : Part) : Prop :=
  p.stride ∈ [1,2,4,8] ∧ p.size = p.stride ∧
  p.block.sites = (List.range p.size).map (zeroSite p.block.id)

instance (p : Part) : Decidable (ZeroEntry p) := by
  unfold ZeroEntry
  infer_instance

/-- Bald can intern an empty string and a zero constant together.
Allow the SHF_STRINGS bit alone to differ, only for a single whole
zero unit at exactly the same virtual address and file offset. -/
def SameZeroAt (p q : Part) (a b : Base) : Prop :=
  p.flags ^^^ q.flags = 32 ∧ p.size = q.size ∧
  a.address = b.address ∧ a.file = b.file ∧ ZeroEntry p ∧ ZeroEntry q

instance (p q : Part) (a b : Base) : Decidable (SameZeroAt p q a b) := by
  unfold SameZeroAt
  infer_instance

abbrev SameZero (l : Layout) (p q : Part) :=
  SameZeroAt p q (atId l p.block.id) (atId l q.block.id)

/-- Two smaller inputs can overlap inside a larger host without
one containing the other. They must overlap at the same entity
boundary and at the same relative offset in both coordinates. -/
def sharedAt (x y : Part × Base) :=
  let (p,a) := x
  let (q,b) := y
  related p q && (p.flags == q.flags || decide (SameZeroAt p q a b)) &&
    a.address < b.address + q.size && b.address < a.address + p.size &&
    a.address + b.file == b.address + a.file && a.address % p.stride == b.address % q.stride

def shared (l : Layout) (p q : Part) := sharedAt (withBase l p) (withBase l q)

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
  guard (p.size ≤ q.size)
  let ok : Bool := match actual with
    | some l => shared l p q
    | none => compatible p q
  guard ok
  let small := p.block.sites.map Site.addend
  let large := q.block.sites.map Site.addend
  let shift ← match actual with
    | some l => do
      let a := atId l p.block.id
      let b := atId l q.block.id
      guard (b.address ≤ a.address && a.address + p.size ≤ b.address + q.size)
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

/-- Index the physical writes once. File offsets select buckets, and
membership compares the full field including its relocation operands. -/
def containsFields (required actual : List Field) :=
  let _ : Hashable Field := ⟨fun f => hash f.file⟩
  let index := Std.HashSet.ofList actual
  required.all index.contains

theorem containsFields_iff {required actual : List Field} :
    containsFields required actual = true ↔ ∀ f ∈ required, f ∈ actual := by
  simp [containsFields]

theorem placed_sharing (l : Layout) (ps : List Part) :
    (ps.map (withBase l)).Pairwise (fun p q => ApartAt p q ∨ sharedAt p q = true) ↔
      ps.Pairwise (fun p q => Apart l p q ∨ shared l p q = true) :=
  List.pairwise_map

instance (j : Job) (xs : List Alias) (l : Layout) : Decidable (Preserves j xs l) := by
  unfold Preserves
  rw [← containsFields_iff,show oracle j.source.input = (oracleTable j.source.input).find from rfl]
  -- Disjoint ranges never need a sharing witness. Use the full test
  -- only when the sorted interval check finds an actual overlap.
  by_cases clear : apart l j.parts
  · have sharedOk := (apart_exact ..).mp clear
    rw [iff_true_intro (show j.parts.Pairwise (fun p q => Apart l p q ∨ shared l p q = true)
      from sharedOk.imp (fun h => .inl h))]
    infer_instance
  rw [← placed_sharing,← withBases_eq]
  infer_instance

def Housed (j : Job) (l : Layout) (ps : List Program) :=
  ∀ p ∈ j.parts, Placement ps p (atId l p.block.id)

instance (j : Job) (l : Layout) (ps : List Program) : Decidable (Housed j l ps) := by
  unfold Housed
  rw [← all_placements]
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
