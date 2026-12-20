import PatchRecovery

/-! WAS7.count. Truncate at any byte, including inside either length
field. Only an exact zero-row or one-row frame can succeed. -/
open Aeneas Aeneas.Std Result patch
namespace Wasm.Patch

def truncated (body : Bytes) (n : Std.Usize) (r : Reloc) (cut : Nat) : Image :=
  if cut = 16 + body.val.length ∧ n.val = 0 then some (body.val,[])
  else if cut = 16 + body.val.length + 21 ∧ n.val = 1 then accepted body.val [r]
  else none

theorem onePrefix (s body : Bytes) (n : Std.Usize) (r : Reloc) (cut : Nat)
    (stop : cut ≤ 16 + body.val.length + 21)
    (eq : s.val = (frame body n (record r).val).take cut) :
    decode s ⦃ result => observe result = truncated body n r cut ⦄ := by
  have len : s.val.length = cut := by
    rw [eq,List.length_take]
    simp [frame]
    omega
  by_cases small : cut < 8
  · rw [short s (by omega)]
    simp [observe,truncated,show cut ≠ 16 + body.val.length by omega,
      show cut ≠ 16 + body.val.length + 21 by omega]
  by_cases full : 16 + body.val.length ≤ cut
  case neg =>
    have first := eq
    unfold frame at first
    rw [List.append_assoc,List.append_assoc,List.take_append,
      List.take_of_length_le (show (word body.len).val.length ≤ cut by simp; omega)] at first
    rw [incomplete s body.len _ first (by simp; omega)]
    simp [observe,truncated,show cut ≠ 16 + body.val.length by omega,
      show cut ≠ 16 + body.val.length + 21 by omega]
  let k := cut - (16 + body.val.length)
  have le : k ≤ 21 := by unfold k; omega
  let rest := Slice.from ((record r).val.take k) (by simp; scalar_tac)
  have used : rest.val.length = k := by simp [rest,Nat.min_eq_left le]
  have frameEq : s.val = frame body n rest.val := by
    unfold frame at eq ⊢
    rw [List.take_append,List.take_of_length_le (by simp; omega)] at eq
    have remaining : cut - ((word body.len).val ++ body.val ++ (word n).val).length = k := by
      simp [k]; omega
    rw [remaining] at eq
    simpa [rest] using eq
  by_cases zero : k = 0 ∧ n.val = 0
  · have cutEq : cut = 16 + body.val.length := by unfold k at zero; omega
    let rows : Slice Reloc := Slice.from [] (by simp)
    have count : n = rows.len := UScalar.eq_of_val_eq (by simp [rows,zero.2])
    have empty : rest.val = [] := List.length_eq_zero_iff.mp (used.trans zero.1)
    have wireEq : s.val = wire body rows := by
      rw [frameEq,count,empty]; simp [frame,wire,rows,packed]
    simpa [truncated,cutEq,zero.2,rows,accepted,Valid] using recover s body rows wireEq
  by_cases one : k = 21 ∧ n.val = 1
  · have cutEq : cut = 16 + body.val.length + 21 := by unfold k at one; omega
    let rows : Slice Reloc := Slice.from [r] (by simp; scalar_tac)
    have count : n = rows.len := UScalar.eq_of_val_eq (by simp [rows,one.2])
    have whole : rest.val = (record r).val := by
      simp [rest,one.1,List.take_of_length_le]
    have wireEq : s.val = wire body rows := by
      rw [frameEq,count,whole]; simp [frame,wire,rows,packed]
    simpa [truncated,cutEq,one.2,rows] using recover s body rows wireEq
  rw [malformed s body n rest frameEq (by omega)]
  have noZero : ¬(cut = 16 + body.val.length ∧ n.val = 0) := by unfold k at zero; omega
  have noOne : ¬(cut = 16 + body.val.length + 21 ∧ n.val = 1) := by unfold k at one; omega
  simp only [WP.spec_ok,truncated,ite_eq_right noZero,ite_eq_right noOne]
  rfl

#print axioms onePrefix

end Wasm.Patch
