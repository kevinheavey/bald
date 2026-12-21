import RuntimeAccess

/-! Startup may initialize only the ordinary mutable TLS base in
position-independent output using unshared memory. -/
open Aeneas Aeneas.Std Result kind kind.policy_input runtime
open Wasm.Kind
namespace Wasm.Runtime

abbrev Globals := Slice (SyntheticGlobal × Bool)

def candidate : SyntheticGlobal × Bool → Bool
  | (.TlsBase,true) => true
  | _ => false

open runtime.Options.startup_tls_base.closure.Insts in
theorem scan (xs : Globals) :
    core.slice.iter.IteratorSliceIter.any
      CoreOpsFunctionFnMutTupleShared2PairSyntheticGlobalBoolBool ⟨xs,0⟩ () =
        ok (xs.val.any candidate,
          ⟨xs,core.slice.iter.IteratorSliceIter.visits candidate xs.val⟩) := by
  let pred := CoreOpsFunctionFnMutTupleShared2PairSyntheticGlobalBoolBool
  have call : ∀ x, pred.call_mut () x = ok (candidate x,()) := by
    rintro ⟨g,b⟩
    cases b <;> cases g <;>
      simp [pred,CoreOpsFunctionFnMutTupleShared2PairSyntheticGlobalBoolBool.call_mut,
        candidate,SyntheticGlobal.Insts.CoreCmpPartialEqSyntheticGlobal.eq,
        Discriminant.read_discriminant,SyntheticGlobal.read_discriminant]
  simpa using core.slice.iter.IteratorSliceIter.any_eq pred () candidate call xs 0

theorem startup (o : Options) (xs : Globals) :
    runtime_start o xs = ok (prefer (outputFlags o) && !(thread o).shared_memory &&
      xs.val.any candidate) := by
  simp only [runtime_start,Options.startup_tls_base,(access o).2.2,
    (threading o).1,bind_ok,core.slice.Slice.iter,scan]
  cases prefer (outputFlags o) <;> cases (thread o).shared_memory <;> rfl

theorem mutableBase (xs : Globals) :
    xs.val.any candidate = true ↔ (SyntheticGlobal.TlsBase,true) ∈ xs.val := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨g,b⟩,hx,h⟩
    cases g <;> cases b <;> first | exact hx | contradiction
  · exact fun hx => ⟨_,hx,rfl⟩

#print axioms scan
#print axioms startup
#print axioms mutableBase
end Wasm.Runtime
