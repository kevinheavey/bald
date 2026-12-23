import PeImageRelocations
import Straight

/-! Section numbers in the headers and in the fields that count them. -/
open Aeneas Aeneas.Std Result bald_pe_image_relocations
namespace SectionNumbers
set_option linter.unusedSimpArgs false

/-- A header number counts from one and must fit. -/
theorem next_exact (index : Std.Usize) :
    ∃ r, bald_pe_image_section_layout.next_section_number index = ok r ∧
      (index.val+1 < 2^16 → ∃ n, r = .Ok n ∧ n.val = index.val+1) ∧ (2^16 ≤ index.val+1 → r = .Err ()) := by
  have up : (core.num.Usize.saturating_add index 1#usize).val = min Std.Usize.max (index.val+1) := by
    have top : Std.Usize.max < 2 ^ UScalarTy.Usize.numBits := by
      have := Nat.two_pow_pos UScalarTy.Usize.numBits
      simp only [Std.Usize.max,Std.Usize.numBits]; omega
    unfold core.num.Usize.saturating_add UScalar.saturating_add
    have e : UScalar.max .Usize = Std.Usize.max := by simp [UScalar.max,Std.Usize.max,Std.Usize.numBits]
    rw [e]
    change (BitVec.ofNat UScalarTy.Usize.numBits (min Std.Usize.max (index.val+1))).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) top)]
  have big : 2^16 ≤ Std.Usize.max := by scalar_tac
  unfold bald_pe_image_section_layout.next_section_number U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
    core.num.tryFromUScalar
  simp only [lift,bind_ok,bind_tc_ok]
  have top : UScalar.max .U16 = 2^16-1 := by simp [UScalar.max,U16.max,U16.numBits]
  by_cases fits : index.val+1 < 2^16
  · rw [ite_eq_left (by rw [up,top]; omega)]
    refine ⟨_,rfl,fun _ => ⟨_,rfl,?_⟩,fun h => by omega⟩
    rw [UScalar.cast_val_eq,up]
    simp; omega
  · rw [ite_eq_right (by rw [up,top]; omega)]
    exact ⟨_,rfl,fun h => absurd h fits,fun _ => rfl⟩

/-- The field of an absolute symbol holds the number after the last section, which wraps at 65,535 sections. -/
theorem absolute_exact (count : Std.Usize) (kind : Std.U16) :
    ∃ r, bald_pe_relocation_routing.absolute_section_number count kind = ok r ∧
      if kind.val = 10 ∨ kind.val = 13 then ∃ n, r = some n ∧ n.val = (count.val+1)%2^16 else r = none := by
  have value : (core.num.U16.wrapping_add (UScalar.cast .U16 count) 1#u16).val = (count.val+1)%2^16 := by
    rw [core.num.U16.wrapping_add_val_eq,UScalar.cast_val_eq]; simp [UScalar.size_def]
  unfold bald_pe_relocation_routing.absolute_section_number
  have step : ∀ b, (do
      let b ← (ok b : Result Bool)
      core.bool.Bool.then bald_pe_relocation_routing.absolute_section_number.closure.Insts.CoreOpsFunctionFnOnceTupleU16 b count) =
        ok (if b then some (core.num.U16.wrapping_add (UScalar.cast .U16 count) 1#u16) else none) := by
    intro b
    cases b <;> simp only [bind_ok,bind_tc_ok,core.bool.Bool.then,lift,bald_pe_relocation_routing.absolute_section_number.closure.Insts.CoreOpsFunctionFnOnceTupleU16.call_once,Bool.false_eq_true,ite_true,ite_false]
  by_cases ten : kind = 10#u16
  · subst ten
    refine ⟨_,?_,_,rfl,value⟩
    exact step true
  by_cases thirteen : kind = 13#u16
  · subst thirteen
    refine ⟨_,?_,_,rfl,value⟩
    exact step true
  have no : ¬ (kind.val = 10 ∨ kind.val = 13) := by
    rintro (h | h)
    · exact ten (UScalar.eq_of_val_eq h)
    · exact thirteen (UScalar.eq_of_val_eq h)
  refine ⟨none,?_,by rw [ite_eq_right no]⟩
  split
  · exact absurd rfl ten
  · exact absurd rfl thirteen
  · exact step false

#print axioms next_exact
#print axioms absolute_exact
end SectionNumbers
