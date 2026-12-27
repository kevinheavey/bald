import GlobalFast.Funs

/-! Computing the output section number, binding and calling-convention
flag cannot fail. None of these operations changes the assigned value. -/
open Aeneas Aeneas.Std Result
open Globals Globals.bald_input_types Globals.bald_elf_abi Globals.bald_layout_placement
open Globals.bald_layout_merge_types Globals.bald_resolve_types
namespace LinkReference.GlobalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 9000000

private theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

theorem header (i : Std.U32) : ∃ n, symbol_section i = ok (n,i) := by
  unfold symbol_section core.convert.num.TryFromU16U32.try_from core.num.tryFromUScalar
  split <;> simp only [bind_ok] <;> repeat' first | split | exact ⟨_,rfl⟩

-- Both operations shift four bits. Casting the count to u32 and reducing
-- modulo the width of a byte leaves it unchanged.
private theorem high (x : Std.U8) :
    ∃ i, x >>> 4#i32 = ok i ∧ lift (Std.U8.wrapping_shr x (IScalar.hcast .U32 4#i32)) = ok i := by
  obtain ⟨i,run,_,bits⟩ := returned (Std.U8.ShiftRight_IScalar_spec x 4#i32 (by decide) (by decide))
  refine ⟨i,run,?_⟩
  apply congrArg Result.ok
  exact (UScalar.eq_equiv_bv_eq _ _).mpr bits.symm

private theorem binding (x : Std.U8) :
    ∃ i, x <<< 4#i32 = ok i ∧ Std.U8.wrapping_shl x (IScalar.hcast .U32 4#i32) = i := by
  obtain ⟨i,run,_,bits⟩ := returned (Std.U8.ShiftLeft_IScalar_spec x 4#i32 (by decide) (by decide))
  refine ⟨i,run,?_⟩
  exact (UScalar.eq_equiv_bv_eq _ _).mpr bits.symm

theorem plain (x : Std.U8) (u : Bool) : ∃ b, bald_elf_types.plain_binding x u = ok b := by
  obtain ⟨_,run⟩ := high x
  obtain ⟨_,left⟩ := binding bald_elf_types.STB_GLOBAL
  cases u <;> simp only [bald_elf_types.plain_binding,Bool.false_eq_true,ite_false,ite_true,run,bind_ok]
  all_goals repeat' first | split | simp only [left,bind_ok,lift] | exact ⟨_,rfl⟩

theorem info (g : Global) (x : Std.U8) : ∃ b, Global.impl.defined_info g x = ok b := by
  obtain ⟨_,run⟩ := high x
  obtain ⟨_,strong⟩ := binding bald_elf_types.STB_GLOBAL
  obtain ⟨_,weak⟩ := binding bald_elf_types.STB_WEAK
  simp only [Global.impl.defined_info,run,bind_ok]
  repeat' first | split | simp only [strong,weak,bind_ok,lift] | exact ⟨_,rfl⟩

theorem variant (x : Bool) : ∃ v, (core.convert.num.FromU8Bool.from x <<< 7#i32) = ok v := by
  obtain ⟨i,run,_⟩ := returned
    (Std.U8.ShiftLeft_IScalar_spec (core.convert.num.FromU8Bool.from x) 7#i32 (by decide) (by decide))
  exact ⟨i,run⟩

end LinkReference.GlobalValue
