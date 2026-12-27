import Scalar.Funs
import LinkDispatchWrite

/-! The ordinary x86-64 scalar path bypasses the full dispatcher for
PC32 and for PLT32 with a nonzero target and no branch routes. -/
open Aeneas Aeneas.Std Result bald_output_apply_util
open LinkLayout LinkRepair.Extracted LinkReference.Fresh
namespace LinkReference.Dispatch
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option linter.concreteInstances false

def scalarWrite (s : Buffer) (i : Std.Usize) (symbol : Std.I64) (a p : Std.I64) :
    Result Response := do
  let (ack,dst) ← bald_output_apply_x86_64_section.scalar.write s i symbol a p
  match ack with
  | .Ok () => ok (.Ok false,dst)
  | .Err .Bounds => ok (.Err .bounds,dst)
  | .Err .Range => ok (.Err .range,dst)

theorem scalarChecked (s : Buffer) (i : Std.Usize) (symbol : Std.U64) (a : Std.I64)
    (base off : Std.U64) (small : s.val.length + 8 ≤ Std.Usize.max) :
    scalarWrite s i (UScalar.hcast .I64 symbol) a
      (UScalar.hcast .I64 (core.num.U64.wrapping_add base off)) =
    if i.val + 4 ≤ s.val.length then respond s .range (relative32 s i symbol a base off)
    else ok (.Err .bounds,s) := by
  unfold scalarWrite bald_output_apply_x86_64_section.scalar.write
  dsimp only
  split
  · rename_i outside
    have h : ¬ i.val + 4 ≤ s.val.length := by simp at outside; omega
    simp [h]
  · rename_i inside
    have fit : i.val + 4 ≤ Std.Usize.max := by simp at inside; omega
    have add : ∃ j, i + 4#usize = ok j ∧ j.val = i.val + 4 := by
      apply returns
      step*
    obtain ⟨j,okAdd,pos⟩ := add
    have sum := UScalar.add_equiv i 4#usize
    rw [okAdd] at sum
    have both : i + 4#usize = ok j ∧ lift (Std.Usize.wrapping_add i 4#usize) = ok j :=
      ⟨okAdd,congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr sum.2.2.symm)⟩
    simp only [both,bind_ok]
    by_cases body : i.val + 4 ≤ s.val.length
    · have h : ¬ j > Slice.len s := by simp [pos,body]
      simp only [ite_eq_right h,ite_eq_left body]
      obtain ⟨r,run,_⟩ := returns (relative symbol a base off)
      simp only [relative32,run,bind_ok]
      cases r with
      | Err => simp [respond,reply]
      | Ok y =>
        obtain ⟨dst,store,_⟩ := returns (narrow s i y body)
        simp [respond32,store]
    · have h : j > Slice.len s := by simp [pos]; omega
      simp [h,body]


/-- This is the dispatch at a scalar-eligible site. The outer Rust loop
decides eligibility for the section. Both the kind test and the write
are generated from its Rust helpers. -/
def scalarOrApply (s : Buffer) (i : Direct.ApplyInput) : Result Response := do
  let fast ← bald_output_apply_x86_64_section.scalar.handles i.rtype i.symbol i.branch_routes.isSome
  if fast then scalarWrite s i.off i.symbol i.addend i.place
  else Direct.apply false s i

theorem handles (k : Kind) (symbol : Std.I64) (routed : Bool) :
    bald_output_apply_x86_64_section.scalar.handles (code k) symbol routed =
      ok (decide (k = .pc32 ∨ (k = .plt32 ∧ symbol ≠ 0#i64 ∧ routed = false))) := by
  cases k <;> simp [bald_output_apply_x86_64_section.scalar.handles,LinkRepair.Extracted.code,
    bald_output_apply_x86_64_section.bald_elf_types.R_X86_64_PC32,
    bald_output_apply_x86_64_section.bald_elf_types.R_X86_64_PLT32]
  split <;> simp_all

/-- The fast path and fallback agree even on bounds and range failures. -/
theorem scalar_agrees {k : Kind} {i : Direct.ApplyInput}
    {base off : Std.U64} {t : bald_elf_replace_reloc.Target} {n : Std.U32}
    (h : Static k i base off t n) (ordinary : WordField k) (s : Buffer)
    (small : s.val.length + 8 ≤ Std.Usize.max) :
    scalarOrApply s i = Direct.apply false s i := by
  simp only [scalarOrApply,h.tag,handles,bind_ok,decide_eq_true_eq]
  split
  · rename_i fast
    obtain ⟨b,checked,width⟩ := returns (Fresh.bounds k ordinary.1 s i.off small)
    simp only [apply h ordinary s small,project,checked,bind_ok,width,decide_eq_true_eq,
      h.symbol,h.place,scalarChecked s i.off t.address i.addend base off small]
    rcases fast with rfl | ⟨rfl,_⟩ <;>
      change _ = respond s (if i.off.val + 4 ≤ s.val.length then .range else .bounds)
        (if i.off.val + 4 ≤ s.val.length then relative32 s i.off t.address i.addend base off
          else ok none) <;>
      split <;> simp [respond,reply]
  · rfl

end LinkReference.Dispatch
