import Limits

/-! How large a memory is at first, and its pages. -/
open Aeneas Aeneas.Std Result limits
namespace Wasm.Limits

/-- The bytes in a page. -/
def unitOf : PageSize → Nat
  | .Byte => 1
  | .Standard => 65536

theorem sizes_ok (m : MemoryType) : ∃ all page, sizes m = ok (all,page) ∧ page.val = unitOf m.page ∧ all.val = m.initial.val*unitOf m.page%2^64 := by
  obtain ⟨initial,growth,page,wide⟩ := m
  have run (n : Std.U64) (is : PageSize.bytes page = ok n) : sizes ⟨initial,growth,page,wide⟩ = ok (core.num.U64.wrapping_mul initial n,n) := by
    simp [sizes,MemoryType.bytes,MemoryType.impl.page,is]
  cases page <;> exact ⟨_,_,run _ rfl,by rfl,by rw [core.num.U64.wrapping_mul_val_eq,show UScalar.size .U64 = 2^64 by simp [U64.size,U64.numBits]]; rfl⟩

#print axioms sizes_ok
end Wasm.Limits
