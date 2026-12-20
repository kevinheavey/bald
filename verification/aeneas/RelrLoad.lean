import RelrPublish

/-! Sufficient pass budget for the extracted pipeline. Placement generation
is external. Each retry must carry the new reservation to the next pass. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open History

def Follows (size : WordSize) : Nat → List Placement → Prop
  | _, [] => True
  | slots, p :: ps =>
    p.bytes.val = slots * (wordBytes size).val ∧
    (¬ ((canonicalWords size p).length ≤ slots ∧ p.otherFit) →
      Follows size (max slots (canonicalWords size p).length) ps)

def Admissible (size : WordSize) (cap : Nat) (p : Placement) : Prop :=
  (canonical (p.sites.val.map UScalar.val)).length ≤ cap ∧
  ∀ x ∈ p.sites.val, x.val % 2 = 0 ∧ x.val < 256 ^ (wordBytes size).val

private theorem bounded (size : WordSize) (cap : Nat) (p : Placement)
    (input : Admissible size cap p) : (canonicalWords size p).length ≤ cap := by
  apply Nat.le_trans (reservation _ (by cases size <;> decide) _ _) input.1
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ((canonical_mem _ _).mp hx)
  exact (input.2 y hy).2

def LoadedTable (size : WordSize) (p : Placement) (big : Bool) (table : List Nat) : Prop :=
  let w := (wordBytes size).val
  let sites := p.sites.val.map UScalar.val
  (∀ bias mem, loader w bias (wireCodec w big) ⟨table, mem⟩ =
    freshLoader w bias (freshInitial sites mem)) ∧
  ∀ q, (readWire w big table).count q = if q ∈ sites then 1 else 0

def Loaded (size : WordSize) (p : Placement) (file : List Nat) : Prop :=
  LoadedTable size p false ((file.drop p.offset.val).take p.bytes.val)

theorem loadTable (size : WordSize) (p : Placement)
    (input : ∀ x ∈ p.sites.val, x.val % 2 = 0 ∧ x.val < 256 ^ (wordBytes size).val)
    (big : Bool) (table : List Nat)
    (read : readWire (wordBytes size).val big table = canonical (p.sites.val.map UScalar.val)) :
    LoadedTable size p big table := by
  let w := (wordBytes size).val
  let sites := p.sites.val.map UScalar.val
  have agreed (mem : Memory) :
      Agrees (wireCodec w big) ⟨table, mem⟩ (freshInitial sites mem) := by
    constructor
    · change (readWire w big table).Pairwise (· < ·)
      rw [read]
      exact canonical_sorted sites
    · change ∀ x ∈ readWire w big table, x % 2 = 0
      rw [read]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ((canonical_mem _ _).mp hx)
      exact (input y hy).1
    · change ∀ x ∈ readWire w big table, x < 256 ^ w
      rw [read]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ((canonical_mem _ _).mp hx)
      exact (input y hy).2
    · intro q
      simp [wireCodec, w, read, freshInitial, sites, canonical_mem]
    · intro q; rfl
  refine ⟨fun b m => (agrees_load w b (agreed m)).1, ?_⟩
  intro q
  simpa [freshInitial, wireCodec, w, sites] using (agrees_load w 0 (agreed (fun _ => 0))).2 q

/-- Each retry caused solely by RELR grows the reservation by at least one
slot. Count unrelated refusals separately. The bound is on distinct sites. -/
theorem settledLoader (size : WordSize) (hint : Std.U64) (file : Slice Std.U8)
    (cap slots : Nat) (small : cap < 2^60)
    (ps : List Placement) (valid : ∀ p ∈ ps, Admissible size cap p)
    (carry : Follows size slots ps)
    (budget : cap - slots + (ps.filter (fun p => !p.otherFit)).length < ps.length)
    (room : ∀ p ∈ ps, p.offset.val + max slots cap * (wordBytes size).val ≤ file.val.length) :
    publish size hint file ps ⦃ r =>
      r.1.getLast? = some .published ∧ ∃ p ∈ ps, p.otherFit ∧ Loaded size p r.2 ⦄ := by
  induction ps generalizing slots hint file with
  | nil => simp at budget
  | cons p ps ih =>
    rw [List.forall_mem_cons] at room valid
    rw [Follows] at carry
    have limit := bounded size cap p valid.1
    have input : Valid size p := by
      refine ⟨fun x hx => (valid.1.2 x hx).1, ?_⟩
      cases size <;> simp [wordBytes] at * <;> omega
    rw [publish]
    apply WP.spec_bind (WP.spec_and (onePass size hint file p input)
      (readPublished size hint file p input (fun x hx => (valid.1.2 x hx).2)))
    intro r post
    obtain ⟨eq, read⟩ := post
    have pos : 0 < (wordBytes size).val := by cases size <;> decide
    have fits : (canonicalWords size p).length * (wordBytes size).val ≤ p.bytes.val ↔
        (canonicalWords size p).length ≤ slots := by
      rw [carry.1, Nat.mul_le_mul_right_iff pos]
    by_cases yes : (canonicalWords size p).length ≤ slots ∧ p.otherFit
    · have space : p.offset.val + p.bytes.val ≤ file.val.length := by
        rw [carry.1]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_left slots cap)) _) room.1
      have success : r.1 = .published := by
        have fst := congrArg Prod.fst eq
        have aligned : p.bytes.val % (wordBytes size).val = 0 := by rw [carry.1]; simp
        have count : p.bytes.val / (wordBytes size).val = slots := by rw [carry.1, Nat.mul_div_cancel _ pos]
        simpa [predictPass, fits, space, aligned, count, yes.1, yes.2] using fst
      have loaded := loadTable size p valid.1.2 false _ (read success)
      simp only [success]
      apply (WP.spec_ok _).mpr
      exact ⟨rfl, p, List.mem_cons_self, yes.2, loaded⟩
    · have no : ¬ ((canonicalWords size p).length * (wordBytes size).val ≤ p.bytes.val ∧ p.otherFit) :=
        fun h => yes ⟨fits.mp h.1, h.2⟩
      simp only [predictPass, ite_eq_right no, Prod.mk.injEq] at eq
      rw [eq.1]
      have same : r.2.1.val.length = file.val.length := by simpa using congrArg List.length eq.2
      have fewer : cap - max slots (canonicalWords size p).length +
          (ps.filter (fun q => !q.otherFit)).length < ps.length := by
        cases h : p.otherFit <;> simp [h] at yes budget <;> omega
      have enough : ∀ q ∈ ps, q.offset.val + max (max slots (canonicalWords size p).length) cap *
          (wordBytes size).val ≤ r.2.1.val.length := by
        rw [same, max_assoc, max_eq_right limit]
        exact room.2
      apply WP.spec_bind (ih r.2.2 r.2.1 _ valid.2 (carry.2 yes) fewer enough)
      rintro rest ⟨last, q, mem, fit, loaded⟩
      apply (WP.spec_ok _).mpr
      refine ⟨?_, q, List.mem_cons_of_mem _ mem, fit, loaded⟩
      cases er : rest.1 with
      | nil => simp [er] at last
      | cons a tail => simpa [er] using last

#print axioms settledLoader
end Relr.Extracted
