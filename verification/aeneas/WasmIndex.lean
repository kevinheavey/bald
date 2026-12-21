import Aeneas

/-! The forward u32 range used for feature lists, imports and locals. -/
open Aeneas Aeneas.Std Result
open Aeneas.Std.core.iter.range
namespace Wasm

theorem nextIndex (i n : Std.U32) (lt : i.val < n.val) :
    ∃ j : Std.U32, j.val = i.val + 1 ∧
      core.iter.range.IteratorRange.next StepU32 ⟨i,n⟩ = ok (some i,⟨j,n⟩) := by
  have max := UScalar.hmax n
  have h : i.val < Std.U32.max := by scalar_tac
  simp [core.iter.range.IteratorRange.next,UScalarStep,core.cmp.impls.PartialOrdU32.lt,
    UScalarStep.forward_checked,lt,h]

theorem endIndex (n : Std.U32) :
    core.iter.range.IteratorRange.next StepU32 ⟨n,n⟩ = ok (none,⟨n,n⟩) := by
  simp [core.iter.range.IteratorRange.next,UScalarStep,core.cmp.impls.PartialOrdU32.lt]

#print axioms nextIndex
#print axioms endIndex

end Wasm
