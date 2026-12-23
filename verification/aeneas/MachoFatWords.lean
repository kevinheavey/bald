import LinkFields
import MachoLinkReadCommands

/-! The big-endian words of a universal file's index. -/
open Aeneas Aeneas.Std Result
open LinkBytes (bytes)
namespace MachoFatWords

/-- The value of bytes whose first is the highest. -/
def big (l : List Std.U8) : Nat := Stub.unsigned l.reverse

private theorem shifted : ∀ (l : List Std.U8) (b : Std.U8), Stub.unsigned (l ++ [b]) = Stub.unsigned l + 256^l.length * b.val
  | [], b => by simp [Stub.unsigned]
  | x :: l, b => by
    rw [List.cons_append,Stub.unsigned,shifted l b,Stub.unsigned,List.length_cons,Nat.pow_succ]
    ring

theorem big_cons (b : Std.U8) (l : List Std.U8) : big (b :: l) = 256^l.length * b.val + big l := by
  rw [big,List.reverse_cons,shifted,List.length_reverse,big,Nat.add_comm]

private theorem rounds (l : List Std.U8) (p : Nat) : ∀ (n k acc : Nat), ∃ why : String,
    (forIn (List.range' k n) acc fun i s => do
      let d ← CoreLink.field (bytes l) (p+i) 1
      pure (ForInStep.yield (256*s+d))) =
    (if n = 0 ∨ p+k+n ≤ l.length then .ok (256^n*acc + big (Stub.field l (p+k) n)) else .error why : CoreLink.Result Nat) := by
  intro n
  induction n with
  | zero => intro k acc; exact ⟨"",by simp [big,Stub.field,Stub.unsigned]; rfl⟩
  | succ n ih =>
    intro k acc
    rw [List.range'_succ,List.forIn_cons]
    by_cases h : p+k+1 ≤ l.length
    · obtain ⟨why,step⟩ := ih (k+1) (256*acc + l[p+k].val)
      refine ⟨why,?_⟩
      have one : CoreLink.field (bytes l) (p+k) 1 = .ok l[p+k].val := by
        rw [LinkFields.field_unsigned l (p+k) 1 h,Stub.single l (p+k) h]; simp [Stub.unsigned]
      rw [one]
      change (forIn (List.range' (k+1) n) (256*acc+l[p+k].val) _ : CoreLink.Result Nat) = _
      rw [step]
      have cut : Stub.field l (p+k) (n+1) = l[p+k] :: Stub.field l (p+(k+1)) n := by
        simp only [Stub.field]
        rw [List.drop_eq_getElem_cons (by omega),List.take_succ_cons]; rfl
      by_cases all : p+k+(n+1) ≤ l.length
      · have size : (Stub.field l (p+(k+1)) n).length = n := by simp [Stub.field]; omega
        rw [ite_eq_left (.inr (by omega)),ite_eq_left (.inr all),cut,big_cons,size]
        congr 1; ring
      · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    · refine ⟨s!"truncated field at {p+k}",?_⟩
      have none_ : CoreLink.field (bytes l) (p+k) 1 = .error s!"truncated field at {p+k}" := by
        rw [CoreLink.field,ite_eq_right (by simpa using h)]
      rw [none_,ite_eq_right (by omega)]; rfl

/-- The reference's reader of a number whose first byte is the highest. -/
theorem read (l : List Std.U8) (p n v : Nat) (some_ : 0 < n) : MachoLink.Read.bigEndian (bytes l) p n = .ok v ↔ p+n ≤ l.length ∧ v = big (Stub.field l p n) := by
  obtain ⟨why,run⟩ := rounds l p n 0 0
  have run : MachoLink.Read.bigEndian (bytes l) p n = if n = 0 ∨ p+0+n ≤ l.length then .ok (256^n*0 + big (Stub.field l (p+0) n)) else .error why := by
    rw [← run]
    unfold MachoLink.Read.bigEndian
    simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
    exact bind_pure _
  rw [run]
  by_cases h : p+n ≤ l.length
  · rw [ite_eq_left (.inr h)]; simp [h,eq_comm]
  · rw [ite_eq_right (by omega)]; simp [h]

#print axioms read

end MachoFatWords
