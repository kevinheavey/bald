import LinkKeyChoice

/-! The lookup returns the actual occurrence byte, not just a key.
When a saved row and a probe name the same key, either path supplies
the same cell, including the fallback after the partition end. -/
open Aeneas Aeneas.Std Result KeyNumbers
namespace LinkReference.Keys
set_option maxHeartbeats 2400000

variable {T : Type} {ks : Retained} {row len k : Std.Usize} {seen : Slice T} {probe : Probe}

theorem retained {xs : Slice Std.Usize} {bits : Std.Usize}
    (pos : xs.val[row.val]? = some bits) (key : bits.val / 4 = k.val)
    (nz : 0 < k.val) (probe : Probe) :
    candidate (some xs) row probe = ok k := by
  have same := UScalar.eq_of_val_eq ((saved_value bits).trans key)
  simp only [candidate,pos,key,ite_eq_right nz.ne',same]

theorem reprobe {xs : Slice Std.Usize} {bits : Std.Usize}
    (pos : xs.val[row.val]? = some bits) (flags : bits.val < 4) (probe : Probe) :
    candidate (some xs) row probe = probe () := by
  simp only [candidate,pos,ite_eq_left (Nat.div_eq_of_lt flags)]

theorem same_cell (len : Std.Usize) (seen : Slice T) (h : candidate ks row probe = ok k) :
    occurrence_key (BuiltinFnOnce ..) ks row len seen probe =
      occurrence_key (BuiltinFnOnce ..) none row len seen (fun _ => ok k) := by
  rw [choice,choice,choose,choose,h]
  rfl

theorem cell_key {cell : T} {id : Std.U32} :
    accept seen k = ok (some (cell,id)) ↔
      0 < k.val ∧ k.val < 2^31 ∧ seen.val[k.val-1]? = some cell ∧ id.val = k.val := by
  by_cases fit : k.val < 2^31
  · have exactId : (UScalar.cast .U32 k).val = k.val := by
      rw [UScalar.cast_val_eq,UScalarTy.U32_numBits_eq,Nat.mod_eq_of_lt (show k.val < 2^32 by omega)]
    have eq : UScalar.cast .U32 k = id ↔ id.val = k.val :=
      ⟨fun e => e ▸ exactId,fun e => UScalar.eq_of_val_eq (exactId.trans e.symm)⟩
    rw [accept,ite_eq_left fit,Result.ok.injEq]
    by_cases zero : k.val = 0
    · simp [zero]
    rw [ite_eq_right zero,and_iff_right (Nat.pos_of_ne_zero zero),and_iff_right fit,
      Option.map_eq_some_iff]
    simp only [Prod.mk.injEq,eq]
    grind
  · rw [accept,ite_eq_right fit]
    simp only [fit,false_and,and_false]
    simp

theorem chosen {cell : T} {id : Std.U32} :
    occurrence_key (BuiltinFnOnce ..) ks row len seen probe = ok (some (cell,id)) ↔
      0 < len.val ∧ ∃ key, candidate ks row probe = ok key ∧ 0 < key.val ∧
        key.val < 2^31 ∧ seen.val[key.val-1]? = some cell ∧ id.val = key.val := by
  rw [choice,choose]
  by_cases empty : len.val = 0
  · simp [empty]
  by_cases out : seen.val.length = 0
  · have nil := List.length_eq_zero_iff.mp out
    simp [nil]
  rw [ite_eq_right (not_or_intro empty out),and_iff_right (Nat.pos_of_ne_zero empty)]
  cases hit : candidate ks row probe <;> simp [cell_key]

end LinkReference.Keys
