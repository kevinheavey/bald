import SystemLinkMeaning

/-! The required-section test reads the resolved location of each -u name.
It does not require every definition, or even every retained NOBITS section.
Keep file ordinals in the keys throughout the placement lookup. -/
namespace LinkReference.Equivalence.DriverImageRequired
open Std SystemLink SystemLink.Meaning

def forced (p : Selection) : HashSet Section :=
  .ofList <| p.options.undefined.filterMap fun name => do
    match p.link.place (← p.link.source.index[name]?) with
    | .inside f n _ => some (f,n)
    | _ => none

theorem forced_iff (p : Selection) (s : Section) :
    (forced p).contains s = true ↔
      ∃ name ∈ p.options.undefined, ∃ k off, p.link.source.index[name]? = some k ∧
        p.link.place k = .inside s.1 s.2 off := by
  rw [forced,HashSet.contains_ofList,List.contains_iff_mem,List.mem_filterMap]
  constructor
  · rintro ⟨name,mem,hit⟩
    cases eq : p.link.source.index[name]? with
    | none => simp [eq] at hit
    | some k =>
      simp only [eq,Option.bind_eq_bind,Option.bind_some] at hit
      split at hit
      · next f n off loc => cases hit; exact ⟨name,mem,k,off,eq,loc⟩
      · cases hit
  · rintro ⟨name,mem,k,off,hit,loc⟩
    exact ⟨name,mem,by simp [hit,loc]⟩

def Needed (p : Selection) (a : Atom) : Prop :=
  a.data.size ≠ 0 ∧ a.data.zero = false ∧ Case.whole a.data = true ∧
    (Live.implicit a.data = true ∨ (forced p).contains (a.file,a.data.index) = true)

theorem required_iff (c : Case) :
    c.required = true ↔ ∀ a ∈ c.program.atoms, Needed c.program a →
      ∃ addr, c.places.base[((a.file,a.data.index) : Section)]? = some addr := by
  unfold Case.required
  rw [Array.all_eq_true_iff_forall_mem]
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  change (a.data.size == 0 || a.data.zero || !Case.whole a.data ||
    !(Live.implicit a.data || (forced c.program).contains (a.file,a.data.index)) ||
    c.places.base.contains (a.file,a.data.index)) = true ↔ _
  rw [HashMap.contains_eq_isSome_getElem?]
  simp only [Needed,Bool.or_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,
    beq_iff_eq,Option.isSome_iff_exists]
  grind

/-- Observations of Sections.placements (decoded output section and offset)
and Addresses.outputs (assigned virtual address). A missing row at either
step must stay missing, even if another output starts at address zero. -/
structure Rows where
  piece : Nat → Nat → Option (Nat × Nat)
  output : Nat → Option Nat

def Rows.address (r : Rows) (keep : Nat → Nat → Bool) (s : Section) : Option Nat := do
  guard (keep s.1 s.2)
  let (i,off) ← r.piece s.1 s.2
  return (← r.output i) + off

def index (addr : Section → Option Nat) (xs : List Section) : HashMap Section Nat :=
  xs.foldr (fun s m => match addr s with
    | some v => m.insert s v
    | none => m) {}

private theorem lookup (addr : Section → Option Nat) (xs : List Section) (s : Section) :
    (index addr xs)[s]? = if s ∈ xs then addr s else none := by
  induction xs with
  | nil => simp [index]
  | cons t ts ih =>
    unfold index at *
    rw [List.foldr_cons]
    by_cases eq : s = t
    · subst t
      cases h : addr s <;> simp [ih,h]
    · cases addr t <;> simp [HashMap.getElem?_insert,ih,eq,Ne.symm eq]

def Rows.install (r : Rows) (keep : Nat → Nat → Bool) (p : Selection) (w : Places) : Places :=
  {w with base := index (r.address keep) (p.atoms.toList.map fun a => (a.file,a.data.index))}

variable {p : Selection} {a : Atom} (r : Rows) (keep : Nat → Nat → Bool) (w : Places)

theorem placed (mem : a ∈ p.atoms) :
    (r.install keep p w).base[((a.file,a.data.index) : Section)]? =
      r.address keep (a.file,a.data.index) := by
  unfold Rows.install
  rw [lookup,ite_eq_left (List.mem_map.mpr ⟨a,Array.mem_toList_iff.mpr mem,rfl⟩)]

/-- Exact remaining inputs for a nonempty root set. In particular, no
assumption about unrelated pieces, global separation or layout success. -/
theorem rows_iff (p : Selection) (f : File) :
    (Case.mk p (r.install keep p w) f).required = true ↔
      ∀ a ∈ p.atoms, Needed p a →
        keep a.file a.data.index = true ∧
        ∃ i off base, r.piece a.file a.data.index = some (i,off) ∧ r.output i = some base := by
  rw [required_iff]
  refine forall_congr' fun a => forall_congr' fun mem => forall_congr' fun _ => ?_
  rw [placed r keep w (p := p) (a := a) mem]
  cases h : keep a.file a.data.index <;>
    simp [Rows.address,h,guard,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,i,off,slot,base,found,rfl⟩
    exact ⟨i,⟨off,slot⟩,base,found⟩
  · rintro ⟨i,⟨off,slot⟩,base,found⟩
    exact ⟨_,i,off,slot,base,found,rfl⟩

#print axioms forced_iff
#print axioms required_iff
#print axioms placed
#print axioms rows_iff
end LinkReference.Equivalence.DriverImageRequired
