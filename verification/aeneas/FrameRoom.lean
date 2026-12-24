import LayoutUnwind
import Straight

/-! The room that the layout leaves for the search table of `.eh_frame_hdr`: exactly the bytes that `FrameTable` writes for this number of rows. -/
open Aeneas Aeneas.Std Result
open bald_layout_unwind bald_eh_frame_policy
namespace FrameRoom

deriving instance DecidableEq for Table

theorem omits (t : Table) : Table.Insts.CoreCmpPartialEqTable.eq t .Omit = ok (decide (t = .Omit)) := by
  cases t <;> simp [Table.Insts.CoreCmpPartialEqTable.eq,Discriminant.read_discriminant,Table.read_discriminant]

/-- A table with distances of 32 bits has 12 bytes and 8 for each function, one with 64 bits 16 and 16. -/
theorem table_size_exact (eh : bald_layout_script_types.EhFrames) (table : eh.table ≠ .Omit) (few : eh.fde_count.val < 2^32) :
    ∃ n, table_size eh = ok n ∧ n.val = if eh.wide_hdr then 16+16*eh.fde_count.val else 12+8*eh.fde_count.val := by
  have no : Table.Insts.CoreCmpPartialEqTable.eq eh.table .Omit = ok false := by rw [omits,decide_eq_false table]
  have max_ : Std.U64.max = 2^64-1 := by scalar_tac
  have cast_ : (UScalar.cast .U64 eh.fde_count).val = eh.fde_count.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change _ < 2^64; omega)
  obtain ⟨width,pick,widths⟩ : ∃ w : Std.U64, (if eh.wide_hdr = true then ok 8#u64 else ok 4#u64 : Result Std.U64) = ok w ∧ w.val = if eh.wide_hdr then 8 else 4 := by
    cases eh.wide_hdr <;> exact ⟨_,rfl,rfl⟩
  have small : width.val ≤ 8 := by rw [widths]; split <;> decide
  obtain ⟨a,add₁,wadd₁,val₁⟩ := Straight.plus64 8#u64 width (by change 8+width.val ≤ _; omega)
  change a.val = 8+width.val at val₁
  obtain ⟨b,mul₁,wmul₁,val₂⟩ := Straight.times64 (UScalar.cast .U64 eh.fde_count) 2#u64 (by change (UScalar.cast .U64 eh.fde_count).val*2 ≤ _; omega)
  change b.val = (UScalar.cast .U64 eh.fde_count).val*2 at val₂
  have less : b.val*width.val ≤ b.val*8 := Nat.mul_le_mul_left _ small
  obtain ⟨c,mul₂,wmul₂,val₃⟩ := Straight.times64 b width (by omega)
  obtain ⟨n,add₂,wadd₂,val₄⟩ := Straight.plus64 a c (by omega)
  have b₁ := And.intro add₁ wadd₁
  have b₂ := And.intro mul₁ wmul₁
  have b₃ := And.intro mul₂ wmul₂
  have b₄ := And.intro add₂ wadd₂
  refine ⟨n,?_,?_⟩
  · unfold table_size
    refine (Straight.pass pick _).trans ?_
    simp only [no,bind_ok,Bool.false_eq_true,ite_false,lift,b₁,b₂,b₃,b₄]
  · rw [val₄,val₃,val₂,val₁,cast_,widths]
    split <;> omega

/-- A settled count replaces that of the collector, and a table stays one. -/
theorem settle_exact (eh : bald_layout_script_types.EhFrames) (count : Option Std.Usize) (table : eh.table ≠ .Omit) :
    ∃ r, settle eh count = ok r ∧ r.fde_count = count.getD eh.fde_count ∧ r.table ≠ .Omit ∧ r.size = eh.size ∧ r.frags = eh.frags ∧
      r.wide_hdr = eh.wide_hdr ∧ r.generated = eh.generated := by
  have no : Table.Insts.CoreCmpPartialEqTable.eq eh.table .Omit = ok false := by rw [omits,decide_eq_false table]
  cases count with
  | none => exact ⟨eh,rfl,rfl,table,rfl,rfl,rfl,rfl⟩
  | some n =>
    by_cases zero : n = 0#usize <;> cases gnu : eh.input <;>
      simp [settle,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,no,zero,gnu,Input.Insts.CoreCmpPartialEqInput.eq,Discriminant.read_discriminant,Input.read_discriminant]

#print axioms table_size_exact
#print axioms settle_exact
end FrameRoom
