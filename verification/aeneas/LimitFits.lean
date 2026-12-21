import LimitValid

/-! A fitting memory cannot fail because of wrapped byte arithmetic,
even when the rounded-up page count could describe all 2^64 bytes.
Any explicit maximum bounds the mathematical product. -/
open Aeneas Aeneas.Std Result limits
namespace Wasm.Limits

theorem explicit_bounds {x} (f : Fits x) (n : Request) (m : x.config.maximum = .Bytes n) :
    initialPages x * span x ≤ (bytes n).val ∧ (bytes n).val / span x ≤ capacity x := by
  obtain ⟨a,hi⟩ := f.maximum n m
  have g := f.grows ((bytes n).val / span x) (by simp [maxPages,m])
  have cover := Nat.mul_le_mul_right (span x) g
  rw [mul _ _ a] at cover
  rw [byteCap] at hi
  refine ⟨cover, Nat.le_of_mul_le_mul_right ?_ (nonzero x)⟩
  rw [mul _ _ a]
  exact (le_min_iff.mp hi).2

theorem enough {x} (f : Fits x) : reports x = [] := by
  have h := heap_valid f
  have r := initial_valid f
  have q := initial_exact h r
  rw [silent,clean,format_ok]
  refine ⟨⟨h,r,?_⟩,?_,?_,(grows_iff h r).mpr f.grows⟩
  · intro n e
    obtain ⟨a,hi⟩ := f.maximum n e
    have b := (explicit_bounds f n e).1
    rw [byteCap] at hi
    rw [scale,q,Nat.mod_eq_of_lt (lt_of_le_of_lt b (lt _))]
    exact ⟨a,b,(le_min_iff.mp hi).1⟩
  · rw [PageOK,q,pageCap]
    exact f.encodable
  · intro n e
    rw [scale,pageCap]
    exact (explicit_bounds f n e).2

theorem accepts_iff (x : LimitErrors) : reports x = [] ↔ Fits x := ⟨valid,enough⟩

theorem is_shared (x : LimitErrors) :
    (match grow x with | .Shared _ => true | _ => false) = x.shared := by
  cases m : x.config.maximum <;> cases h : x.shared <;> by_cases z : pages x = 0#u64 <;>
    simp [grow,growth,m,h,automatic,bounded,z]

theorem layout (x : LimitErrors) :
    (Fits x ∧
      MemoryConfig.limits x.config x.heap_base x.memory64 x.shared x.pic =
        ok (.Ok (descriptor x)) ∧
      (descriptor x).initial.val = initialPages x ∧
      (cap (descriptor x).growth).map UScalar.val = maxPages x ∧
      (descriptor x).page = x.config.page ∧
      (descriptor x).memory64 = x.memory64 ∧
      (match (descriptor x).growth with | .Shared _ => true | _ => false) = x.shared) ∨
    (¬Fits x ∧
      MemoryConfig.limits x.config x.heap_base x.memory64 x.shared x.pic = ok (.Err x) ∧
      LimitErrors.diagnostics x = ok (output (reports x)) ∧
      (output (reports x)).val = reports x ∧ reports x ≠ []) := by
  rw [limits_eq]
  by_cases fit : Fits x
  · have h := heap_valid fit
    have r := initial_valid fit
    exact .inl ⟨fit,congrArg ok ((accepts x).mpr (enough fit)),initial_exact h r,
      maximum_exact h r,rfl,rfl,is_shared x⟩
  · have bad := mt valid fit
    exact .inr ⟨fit,congrArg ok ((rejects x).mpr bad),diagnostics x,recorded x,bad⟩

#print axioms explicit_bounds
#print axioms enough
#print axioms accepts_iff
#print axioms layout
end Wasm.Limits
