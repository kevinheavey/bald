import Aeneas

/-! Names in a string table. -/
open Aeneas Aeneas.Std
namespace NameText

/-- The bytes of a name start at its offset in the strings and end before the first zero. -/
def Named (strings : List Std.U8) (offset : Nat) (text : List Nat) : Prop :=
  ∃ rest, (strings.drop offset).map UScalar.val = text ++ 0 :: rest ∧ 0 ∉ text

/-- The same as bits. -/
theorem Named.bits {strings : List Std.U8} {offset : Nat} {text : List Nat} (h : Named strings offset text) :
    ∃ rest, (strings.drop offset).map UScalar.bv = (text.map fun n => BitVec.ofNat 8 n) ++ 0#8 :: rest ∧
      (0#8) ∉ (text.map fun n => BitVec.ofNat 8 n) ∧ (text.map fun n => BitVec.ofNat 8 n).map BitVec.toNat = text := by
  obtain ⟨more,is,clean⟩ := h
  have back : (text.map fun n => BitVec.ofNat 8 n).map BitVec.toNat = text := by
    rw [List.map_map]
    refine (List.map_congr_left fun n mem => ?_).trans (List.map_id _)
    have : n ∈ (strings.drop offset).map UScalar.val := by rw [is]; simp [mem]
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp this
    exact Nat.mod_eq_of_lt x.hBounds
  refine ⟨more.map fun n => BitVec.ofNat 8 n,?_,fun mem => ?_,back⟩
  · have := congrArg (List.map fun n => BitVec.ofNat 8 n) is
    simpa [List.map_map,Function.comp_def] using this
  · have : (0#8 : BitVec 8).toNat ∈ (text.map fun n => BitVec.ofNat 8 n).map BitVec.toNat := List.mem_map_of_mem mem
    rw [back] at this
    exact clean this

/-- Reading until the first zero gives the name. -/
theorem Named.until {strings : List Std.U8} {offset : Nat} {text : List Nat} (h : Named strings offset text) :
    ((strings.drop offset).takeWhile (· ≠ 0#u8)).map UScalar.val = text := by
  obtain ⟨more,is,clean⟩ := h
  generalize strings.drop offset = l at is ⊢
  induction text generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons x l =>
      have zero : x.val = 0 := by simpa using (List.cons.inj is).1
      obtain rfl : x = 0#u8 := UScalar.eq_of_val_eq zero
      rw [List.takeWhile_cons_of_neg (by simp)]; rfl
  | cons n text ih =>
    cases l with
    | nil => simp at is
    | cons x l =>
      obtain ⟨first,rest⟩ := List.cons.inj is
      obtain ⟨some_,clean⟩ := not_or.mp (List.mem_cons.not.mp clean)
      rw [List.takeWhile_cons_of_pos (by
        simp only [decide_eq_true_eq]
        rintro rfl
        exact some_ (by simpa using first)),List.map_cons,ih clean l rest,first]

end NameText
