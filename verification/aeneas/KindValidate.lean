import KindReasons

/-! Relate the short-circuiting linker to its complete conflict mask.
Copy an explicit name only if all checks at this stage succeeded. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link
namespace Wasm.Kind.Link

private theorem supply {A B : Type} {x : Result A} {f : A → Result B} {goal : Result B}
    (v : A) (eq : x = ok v) (next : f v = goal) : (do let a ← x; f a) = goal := by
  rw [eq,bind_ok,next]

private theorem orB (a b : Bool) :
    (if a then ok true else ok b) = ok (a || b) := by
  cases a <;> rfl

private theorem andB (a b : Bool) :
    (if a then ok b else ok false) = ok (a && b) := by
  cases a <;> rfl

abbrev Verdict := core.result.Result Validated Errors

def verdict (o : LinkOptions) (q : Requests) (t : table.Configured) : Result Verdict :=
  if reject o q t then ok (.Err ⟨o,q,ambiguous t⟩)
  else do
    let e ← select o.entry (entry q)
    ok (.Ok ⟨mode q,gc o q,e,sections o.strip o.compress,policyOf t⟩)

theorem validate (o : LinkOptions) (q : Requests) (t : table.Configured) :
    prepare o q t = verdict o q t := by
  obtain ⟨output,correct,shared⟩ := requested q
  rw [prepare,LinkOptions.validate]
  apply supply (o.strip, if compression o then none else some (sections o.strip o.compress))
  · cases h : o.strip <;> cases c : o.compress <;> simp [compression,h,c,keeps,sections]
  simp only [output,ready,shared,bind_ok,uncurry,
    collects,named,orB,andB,← badBase.eq_def]
  have partialEq : (q.relocatable && (names o.entry || (gc o q || (o.compress ||
      (o.force_undefined || (o.shared_memory || o.global_base)))))) = badPartial o q := by
    simp [badPartial,Bool.or_assoc]
  simp only [partialEq,verdict,reject]
  by_cases bad : badKind q
  · simp only [bad,ite_true,Bool.or_true,Bool.true_or]
    cases ht : ambiguous t <;> simp [core.result.Result.is_err]
  rw [Bool.not_eq_true] at bad
  simp only [bad, Bool.false_eq_true, ite_false, Bool.or_false]
  by_cases z : compression o
  · cases ht : ambiguous t <;> simp [z,core.result.Result.is_err]
  by_cases c : ambiguous t
  · simp [z,c,core.result.Result.is_err]
  by_cases miss : o.missing_output
  · simp [z,c,miss,core.result.Result.is_err]; rw [← miss]
  rw [Bool.not_eq_true] at miss
  by_cases p : badPartial o q
  · simp [z,c,miss,p,core.result.Result.is_err]; rw [← miss]
  by_cases base : badBase o q
  · simp [z,c,miss,p,base,core.result.Result.is_err]; rw [← miss]
  simp only [z,c,miss,p,base,defaultName,correct bad,bind_ok,
    Bool.false_or,Bool.false_eq_true,ite_false]
  cases option : o.entry with
  | none => cases entry q <;> simp [select,gc]
  | some s =>
    by_cases h : s = toStr ""
    · subst s; simp [select,gc,show CliText.bytes (toStr "") = [] by decide +kernel]
    have ne : CliText.bytes s ≠ [] := by
      intro he; apply h; exact CliText.same.mpr (by rw [he]; decide +kernel)
    simp [select,gc,h,ne,Aeneas.Std.bind_assoc]

#print axioms validate
end Wasm.Kind.Link
