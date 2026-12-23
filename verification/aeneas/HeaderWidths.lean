import PeWriteValidate

/-! A PE32 header has 32-bit fields for the stack and heap sizes. Only links for i386 refuse a size, and only one that needs more bits. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_validate
namespace HeaderWidths
set_option linter.unusedSimpArgs false

/-- The sizes, in the order of the header, by the names of their options. -/
def sizes (o : ValidationOptions) : List (Str × Std.U64) :=
  [(toStr "/STACK reserve",o.stack_reserve),(toStr "/STACK commit",o.stack_commit),(toStr "/HEAP reserve",o.heap_reserve),(toStr "/HEAP commit",o.heap_commit)]

private theorem search (l : List (Str × Std.U64)) : too_wide_loop ⟨l⟩ = ok (l.find? fun f => decide (2^32 ≤ f.2.val)) := by
  have top : (core.convert.num.FromU64U32.from core.num.U32.MAX).val = 2^32 - 1 := by simp [core.num.U32.MAX,U32.rMax]
  induction l with
  | nil =>
    unfold too_wide_loop
    rw [loop.eq_def]
    simp only [too_wide_loop.body,core.array.iter.IntoIter.next,bind_ok,bind_tc_ok,uncurry,List.find?_nil]
  | cons f l ih =>
    have means : f.2 > core.convert.num.FromU64U32.from core.num.U32.MAX ↔ 2^32 ≤ f.2.val := by
      change (core.convert.num.FromU64U32.from core.num.U32.MAX).val < f.2.val ↔ _
      omega
    have step : too_wide_loop.body ⟨f::l⟩ = ok (if 2^32 ≤ f.2.val then done (some f) else cont ⟨l⟩) := by
      simp only [too_wide_loop.body,core.array.iter.IntoIter.next,bind_ok,bind_tc_ok,uncurry,lift,means]
      split_ifs <;> rfl
    unfold too_wide_loop at ih ⊢
    rw [loop.eq_def]
    simp only [step,List.find?_cons]
    by_cases h : 2^32 ≤ f.2.val
    · simp only [h,ite_true,decide_true,bind_ok]
    · simp only [h,ite_false,decide_false,bind_ok]
      exact ih

/-- The refused size is the first one that does not fit 32 bits, and only on i386, whose machine number is 0x14c. -/
theorem wide_exact (o : ValidationOptions) :
    too_wide o = ok (if o.machine.val = 0x14c then (sizes o).find? fun f => decide (2^32 ≤ f.2.val) else none) := by
  have machine : o.machine = bald_coff_types.IMAGE_FILE_MACHINE_I386 ↔ o.machine.val = 0x14c := by
    have v : bald_coff_types.IMAGE_FILE_MACHINE_I386.val = 0x14c := by simp [bald_coff_types.IMAGE_FILE_MACHINE_I386]
    exact ⟨fun h => by rw [h,v],fun h => UScalar.eq_of_val_eq (h.trans v.symm)⟩
  unfold too_wide
  by_cases h : o.machine.val = 0x14c
  · rw [ite_eq_left (machine.mpr h),ite_eq_left h]
    simp only [core.array.iter.IntoIter.into_iter,bind_ok,bind_tc_ok]
    exact search (sizes o)
  · rw [ite_eq_right (fun e => h (machine.mp e)),ite_eq_right h]

#print axioms wide_exact

end HeaderWidths
