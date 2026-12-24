import FrameStores

/-! What a record holds after any number of relocations, such as those of a personality routine or an exception table: each field has the bytes of its
relocation, and every other byte is that of the input. No two relocations may write the same byte. This holds for every kind of output. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame_runs.stores (Store)
open FrameStores
namespace FrameRelocated

/-- Where a relocation writes, and what. -/
def field (be : Bool) : Store → Option (Nat × List Std.U8)
  | .Nothing => none
  | .Byte at_ v => some (at_.val,[v])
  | .Half at_ v => some (at_.val,(half be v).val)
  | .Word at_ v => some (at_.val,(word be v).val)
  | .Long at_ v => some (at_.val,(long be v).val)
  | .Pointer _ _ => none

/-- The forms that x86-64 has. -/
def Plain : Store → Prop
  | .Pointer _ _ => False
  | _ => True

/-- The byte `q` belongs to the field of `s`. -/
def Covers (be : Bool) (s : Store) (q : Nat) : Prop := ∃ f, field be s = some f ∧ f.1 ≤ q ∧ q < f.1+f.2.length

private theorem slice_other (l t : List Std.U8) {at_ q : Nat} (free : ¬(at_ ≤ q ∧ q < at_+t.length)) : (l.setSlice! at_ t)[q]? = l[q]? := by
  simp only [List.setSlice!,List.getElem?_append,List.getElem?_take,List.getElem?_drop,List.length_append,List.length_take]
  grind

private theorem slice_own (l t : List Std.U8) {at_ i : Nat} (inside : at_+t.length ≤ l.length) (lt : i < t.length) :
    (l.setSlice! at_ t)[at_+i]? = t[i]? := by
  simp only [List.setSlice!,List.getElem?_append,List.getElem?_take,List.getElem?_drop,List.length_append,List.length_take]
  grind

theorem half_length (be : Bool) (v : Std.U16) : (half be v).val.length = 2 := by simp [half]
theorem word_length (be : Bool) (v : Std.U32) : (word be v).val.length = 4 := by simp [word]
theorem long_length (be : Bool) (v : Std.U64) : (long be v).val.length = 8 := by simp [long]

theorem put_other {be : Bool} {s : Store} (plain : Plain s) {out : List Std.U8} {q : Nat} (free : ¬Covers be s q) :
    (put be s out)[q]? = out[q]? := by
  cases s with
  | Nothing => rfl
  | Pointer => exact plain.elim
  | Byte at_ v =>
    have : at_.val ≠ q := fun e => free ⟨_,rfl,by simp [e],by simp [e]⟩
    simp only [put,List.getElem?_set_ne this]
  | Half at_ v => exact slice_other _ _ fun h => free ⟨_,rfl,h⟩
  | Word at_ v => exact slice_other _ _ fun h => free ⟨_,rfl,h⟩
  | Long at_ v => exact slice_other _ _ fun h => free ⟨_,rfl,h⟩

theorem put_own {be : Bool} {s : Store} (plain : Plain s) {out : List Std.U8} (inside : Inside out.length s) {f : Nat × List Std.U8}
    (is : field be s = some f) {i : Nat} (lt : i < f.2.length) : (put be s out)[f.1+i]? = f.2[i]? := by
  cases s with
  | Nothing => cases is
  | Pointer => exact plain.elim
  | Byte at_ v =>
    cases is
    obtain rfl : i = 0 := by simpa using lt
    have inside : at_.val < out.length := inside
    simp [put,inside]
  | Half at_ v => cases is; exact slice_own _ _ (by rw [half_length]; exact inside) lt
  | Word at_ v => cases is; exact slice_own _ _ (by rw [word_length]; exact inside) lt
  | Long at_ v => cases is; exact slice_own _ _ (by rw [long_length]; exact inside) lt

variable {be : Bool} {store : Nat → List Std.U8 → Store} {s : Nat → Store}

theorem others : ∀ (k i : Nat) (out : List Std.U8), (∀ j o, i ≤ j → j < i+k → store j o = s j ∧ Plain (s j)) →
    ∀ q, (∀ j, i ≤ j → j < i+k → ¬Covers be (s j) q) → (applied be store i k out)[q]? = out[q]?
  | 0, _, _, _, _, _ => rfl
  | k+1, i, out, known, q, free => by
    have here := known i out (Nat.le_refl _) (by omega)
    simp only [applied,here.1]
    rw [others k (i+1) _ (fun j o a b => known j o (by omega) (by omega)) q fun j a b => free j (by omega) (by omega)]
    exact put_other here.2 (free i (Nat.le_refl _) (by omega))

theorem fields : ∀ (k i : Nat) (out : List Std.U8), (∀ j o, i ≤ j → j < i+k → store j o = s j ∧ Plain (s j) ∧ Inside out.length (s j)) →
    (∀ j l q, i ≤ j → j < l → l < i+k → Covers be (s j) q → ¬Covers be (s l) q) →
    ∀ j, i ≤ j → j < i+k → ∀ f, field be (s j) = some f → ∀ n < f.2.length, (applied be store i k out)[f.1+n]? = f.2[n]?
  | 0, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | k+1, i, out, known, apart, j, a, b, f, is, n, lt => by
    have here := known i out (Nat.le_refl _) (by omega)
    simp only [applied,here.1]
    rcases Nat.eq_or_lt_of_le a with same | more
    · subst same
      rw [others k (i+1) _ (fun j o a b => ⟨(known j o (by omega) (by omega)).1,(known j o (by omega) (by omega)).2.1⟩) _
        fun l a b => apart i l _ (Nat.le_refl _) (by omega) (by omega) ⟨f,is,by omega,by omega⟩]
      exact put_own here.2.1 here.2.2 is lt
    · exact fields k (i+1) _ (fun j o a b => by rw [put_length]; exact known j o (by omega) (by omega))
        (fun j l q a b c => apart j l q (by omega) b (by omega)) j (by omega) (by omega) f is n lt

#print axioms others
#print axioms fields
end FrameRelocated
