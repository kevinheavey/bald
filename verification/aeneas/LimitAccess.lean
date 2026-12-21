import LimitFits

/-! Check all five public accessors of a returned descriptor. -/
open Aeneas Aeneas.Std Result limits
namespace Wasm.Limits

theorem access (m : MemoryType) :
    observe m = ok (m.initial,cap m.growth,m.page,m.memory64,
      match m.growth with | .Shared _ => true | _ => false) := by
  cases g : m.growth <;>
    simp [observe,MemoryType.impl.initial,MemoryType.maximum,MemoryType.impl.page,
      MemoryType.impl.memory64,MemoryType.shared,g,cap]

theorem publicLayout (x : LimitErrors) :
    (Fits x ∧ ∃ m lo hi,
      MemoryConfig.limits x.config x.heap_base x.memory64 x.shared x.pic = ok (.Ok m) ∧
      observe m = ok (lo,hi,x.config.page,x.memory64,x.shared) ∧
      lo.val = initialPages x ∧ hi.map UScalar.val = maxPages x) ∨
    (¬Fits x ∧ ∃ e messages,
      MemoryConfig.limits x.config x.heap_base x.memory64 x.shared x.pic = ok (.Err e) ∧
      LimitErrors.diagnostics e = ok messages ∧ messages.val = reports x ∧
      messages.val ≠ [] ∧ messages.val.length ≤ 8) := by
  rcases layout x with ⟨fit,run,lo,hi,p,w,s⟩ | ⟨bad,run,d,eq,nonempty⟩
  · exact .inl ⟨fit,descriptor x,_,_,run,by
      rw [access,p,w]
      exact congrArg (fun v => ok ((descriptor x).initial,cap (descriptor x).growth,
        x.config.page,x.memory64,v)) s,lo,hi⟩
  · exact .inr ⟨bad,x,_,run,d,eq,by rw [eq]; exact nonempty,by rw [eq]; exact length x⟩

#print axioms access
#print axioms publicLayout
end Wasm.Limits
