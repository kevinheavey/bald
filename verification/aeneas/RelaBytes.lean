import LeFields
import RelaTable

/-! The 24 bytes of a relocation with an addend, for examples in which `bytemuck` is replaced. -/
open Aeneas Aeneas.Std RelaTable
namespace RelaBytes

def spelled (v : Std.U64) : List Std.U8 := (core.num.U64.to_le_bytes v).val
def row (site info : Std.U64) (addend : Std.I64) : List Std.U8 := spelled site ++ spelled info ++ spelled ⟨addend.bv⟩

theorem long (site info : Std.U64) (addend : Std.I64) : (row site info addend).length = 24 := by simp [row,spelled]

theorem read (site info : Std.U64) (addend : Std.I64) : word (row site info addend) 0 = site.val ∧ word (row site info addend) 8 = info.val ∧ word (row site info addend) 16 = (addend.val % 2^64).toNat := by
  have value (v : Std.U64) : Stub.unsigned (spelled v) = v.val := LeFields.value64 v
  have eight (v : Std.U64) : (spelled v).length = 8 := by simp [spelled]
  have all : row site info addend = spelled site ++ (spelled info ++ spelled ⟨addend.bv⟩) := by rw [row,List.append_assoc]
  refine ⟨?_,?_,?_⟩ <;> rw [all,word,Stub.field]
  · rw [List.drop_zero,List.take_append_of_le_length (by rw [eight]),List.take_of_length_le (by rw [eight]),value]
  · rw [List.drop_append_of_le_length (by rw [eight]),List.drop_eq_nil_of_le (by rw [eight]),List.nil_append,List.take_append_of_le_length (by rw [eight]),
      List.take_of_length_le (by rw [eight]),value]
  · rw [show 16 = (spelled site).length+8 by rw [eight],List.drop_length_add_append,List.drop_append_of_le_length (by rw [eight]),List.drop_eq_nil_of_le (by rw [eight]),List.nil_append,
      List.take_of_length_le (by rw [eight]),value]
    show addend.bv.toNat = (addend.bv.toInt % 2^64).toNat
    have small : addend.bv.toNat < 2^64 := addend.bv.isLt
    have e : addend.bv.toInt % ((2^64 : Nat) : Int) = addend.bv.toNat := by
      rw [BitVec.toInt_eq_toNat_bmod]
      exact Int.bmod_emod.trans (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast small))
    exact (congrArg Int.toNat e).symm

end RelaBytes
