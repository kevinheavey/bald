import Straight
import DynMergeRust

/-! Functions that compare a name with fixed words. Every comparison leaves the fact that the name is the word or another one. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic.Merge
namespace NameTests

def bytes (s : Slice Std.U8) : List Nat := s.val.map UScalar.val

/-- The call returns, and its result has the property. -/
def Gives {α : Type} (P : α → Prop) (m : Result α) : Prop := ∃ x, m = ok x ∧ P x

theorem Gives.next {α β : Type} {P : α → Prop} {Q : β → Prop} {m : Result α} {f : α → Result β} (h : Gives P m)
    (k : ∀ x, P x → Gives Q (f x)) : Gives Q (m >>= f) := by
  obtain ⟨x,run,p⟩ := h
  obtain ⟨y,more,q⟩ := k x p
  exact ⟨y,(Straight.pass run f).trans more,q⟩

theorem Gives.either {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {x y : Result α} (yes : c → Gives P x)
    (no : ¬c → Gives P y) : Gives P (if c then x else y) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

/-- Comparing a name with a word of the same length. -/
theorem Gives.word {α : Type} {P : α → Prop} {k : Std.Usize} {n : Slice Std.U8} (x : Array Std.U8 k) (m : Std.Usize)
    (f : Std.I32 → Result α) (a : Slice.len n = m) (b : k.val = m.val) (yes : bytes n = x.val.map UScalar.val → Gives P (f 0#i32))
    (no : ∀ i, i ≠ 0#i32 → bytes n ≠ x.val.map UScalar.val → Gives P (f i)) :
    Gives P (do let i ← core.intrinsics.slice_prefix_mismatch n (Array.to_slice x) m; f i) := by
  have a' : n.length = m.val := by rw [← a]; simp
  have x' : (Array.to_slice x).length = m.val := by simp [b]
  obtain ⟨i,run,is⟩ := Straight.result (core.intrinsics.slice_prefix_mismatch.spec n (Array.to_slice x) m (by omega) (by omega))
  rw [run,bind_ok]
  have whole : n.val.take m.val = (Array.to_slice x).val.take m.val ↔ bytes n = x.val.map UScalar.val := by
    rw [List.take_of_length_le (Nat.le_of_eq a'),List.take_of_length_le (Nat.le_of_eq x')]
    have inj : Function.Injective (List.map (UScalar.val : Std.U8 → Nat)) := List.map_injective_iff.mpr fun _ _ => UScalar.eq_of_val_eq
    constructor
    · intro h; unfold bytes; rw [h]; simp [Array.to_slice]
    · intro h; apply inj; simpa [bytes,Array.to_slice] using h
  rw [whole] at is
  by_cases h : i = 0#i32
  · subst h; exact yes (is.mp rfl)
  · exact no i h fun e => h (is.mpr e)

theorem size (n : Slice Std.U8) : (bytes n).length = (Slice.len n).val := by simp [bytes]

theorem lengths {n m : List Nat} (h : n.length ≠ m.length) : n ≠ m := by rintro rfl; exact h rfl

theorem absent {n : List Nat} {words : List (List Nat)} (h : ∀ w ∈ words, n ≠ w) : words.contains n = false := by
  rw [← Bool.not_eq_true,List.contains_iff_mem]; exact fun m => h n m rfl

/-- The function returns whether the name is one of the words. -/
abbrev Among (words : List (List Nat)) (n : Slice Std.U8) (m : Result Bool) : Prop := Gives (fun b => b = words.contains (bytes n)) m

/-- No comparison so far has found one of these words. -/
macro "absent" : tactic => `(tactic| (
  refine absent ?_
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  (repeat' apply And.intro) <;> first
    | assumption
    | (apply lengths; rw [size]; simp only [List.length_cons,List.length_nil]; scalar_tac)))

/-- Goes through all comparisons of a function that only compares its name. The words have to be lists of numbers. -/
macro "among" : tactic => `(tactic| (
  try simp only [lift,bind_ok]
  repeat' first
    | refine Gives.word _ _ _ (by assumption) rfl (fun e => ⟨_,rfl,by rw [e]; decide⟩) (fun _ _ _ => ?_)
    | (split <;> first | contradiction | skip)
  all_goals exact ⟨_,rfl,Eq.symm (by absent)⟩))
end NameTests
