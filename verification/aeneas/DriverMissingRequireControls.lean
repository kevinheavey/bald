import DriverMissingRequireNative

/-! Check the adapter independently of the binding and report hypotheses. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverMissingRequire
open bald_undefined_diagnose DriverDiagnoseJoin DriverRefusalJob
set_option maxRecDepth 16384

variable {σ τ S : Type} [Foreign σ] [bald_args.Foreign τ]
  {d : CommandClaim.Driver τ} {disk : CoreLink.Files} {paths : List String}
  {out : bald_args.bald_args_finish.Finished (σ := τ)} (c : Caller σ)

/-- Even a stale nonempty policy vector cannot affect either iterator. -/
theorem early (domain : DriverGnuDomain.Domain disk (DriverGnuDomain.argv true paths))
    (t : Translation d disk paths out S) :
    names (applyOptions out c).path = ok (Slice.new String) := by
  let q := (applyOptions out c).path
  exact (@DriverQuietRequired.early (DriverQuietRequired.Policy σ) _ q.policy q.elf q.dsos
    (translated domain t).2.1).2

/-- Mutating only the final required names destroys the input invariant,
even if the old caller's vector was empty. This says nothing about early
for a deferred name, which can itself return an empty slice. -/
theorem changed (result : bald_args.bald_args_finish.Finished (σ := τ)) (symbolName : String) :
    let changed := { result with elf.dynamic.require_defined := alloc.vec.Vec.from [symbolName] (by scalar_tac) }
    let actual := applyOptions changed c
    actual.path.elf.dynamic.require_defined.val = [symbolName] ∧
    (∀ bound aliased restored, ¬ Before actual bound aliased restored) ∧
    actual.path.dsos = c.path.dsos ∧ actual.files = c.files := by
  refine ⟨rfl,?_,rfl,rfl⟩
  intro bound aliased restored h
  have bad : [symbolName] = [] := h.earlier.empty
  contradiction

#print axioms early
#print axioms changed
end LinkReference.Equivalence.DriverMissingRequire
