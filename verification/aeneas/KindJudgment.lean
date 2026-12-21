import KindRules

/-! Public validation succeeds precisely when every rule is clear.
The nonempty entry of a successful request is either the borrowed
default or an owned copy of the user's UTF-8 spelling. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link
namespace Wasm.Kind.Link

def Success (o : LinkOptions) (q : Requests) (t : table.Configured) (v : Validated) : Prop :=
  flags (.Ok v.kind) = q ∧ t = .Ready v.table ∧ v.gc = gc o q ∧
  Chosen (entry q) o.entry v.entry ∧
  policy_flags v.sections = ok (all o.strip,!(keeps o.strip),o.compress) ∧
  (q.relocatable = true → v.gc = false ∧ o.compress = false) ∧
  (o.compress = true → keeps o.strip = false)

theorem judgment (o : LinkOptions) (q : Requests) (t : table.Configured)
    (text : valid o.entry) :
    let checks := conditions o q (ambiguous t)
    (checks.any id = false ∧ ∃ v, prepare o q t = ok (.Ok v) ∧ Success o q t v) ∨
    (checks.any id = true ∧ ∃ e, prepare o q t = ok (.Err e) ∧
      e.rules = ok (tableOf e) ∧ (tableOf e).val.map Prod.fst = checks ∧
      (tableOf e).val.map Prod.snd = labels) := by
  intro checks
  have test : checks.any id = reject o q t := active o q t
  rw [test,validate,verdict]
  by_cases bad : reject o q t
  · obtain ⟨run,flagsEq,textEq,_⟩ := mask o q t
    exact .inr ⟨bad,⟨o,q,ambiguous t⟩,by simp [bad],run,flagsEq,textEq⟩
  rw [Bool.not_eq_true] at bad
  obtain ⟨e,selects,chosen⟩ := spelling _ (entry q) text
  refine .inl ⟨bad,⟨mode q,gc o q,e,sections o.strip o.compress,policyOf t⟩,by simp [bad,selects],?_⟩
  simp only [reject,Bool.or_eq_false_iff] at bad
  rcases bad with ⟨⟨⟨⟨⟨zip,output⟩,_⟩,tableOk⟩,partialOk⟩,_⟩
  refine ⟨(requested q).2.1 output,?_,rfl,chosen,
    exposed o.strip o.compress (by rw [← compression,zip]; rfl),?_,?_⟩
  · cases t <;> simp_all [ambiguous,policyOf]
  · intro r
    change gc o q = false ∧ _
    simp [badPartial,r] at partialOk
    tauto
  · intro z
    simpa [compression,z] using zip

#print axioms judgment
end Wasm.Kind.Link
