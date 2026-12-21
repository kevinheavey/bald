import UnresolvedResolve

/-! Resolve an arbitrary prefix without discarding the switches needed
by later edits. In particular an error need not persist to the end. -/
open Aeneas Aeneas.Std Result unresolved
namespace Wasm.Undefined

def evaluate (xs : List Flag) : Result Answer := do
  let q ← fresh
  let q ← run xs q
  query q

def observe (xs ys : List Flag) : Result (Answer × Requests) := do
  let q ← fresh
  let q ← run xs q
  let first ← query q
  let q ← run ys q
  ok (first,q)

theorem evaluate_eq (xs : List Flag) :
    evaluate xs = ok (verdict (state xs initial)) := by
  simp only [evaluate,start,bind_ok,history,resolve]

theorem invalid (xs : List Flag) (s : Str) :
    evaluate xs = ok (.Err s) ↔
      xs.reverse.findSome? operand = some s ∧ ¬ recognized s := by
  simp only [evaluate,start,bind_ok,history,bad]
  cases h : xs.reverse.findSome? operand <;> simp [state,initial,h]

theorem accumulated (q : Requests) (xs ys : List Flag) :
    state (xs ++ ys) q = state ys (state xs q) := by
  have steps : run (xs ++ ys) q = run ys (state xs q) := by
    induction xs generalizing q with
    | nil => simp [state]
    | cons x xs ih =>
      have tail : state (x::xs) q = state xs (change q x) := by
        have h := history (x::xs) q
        simp only [run,event_eq,bind_tc_ok,history,ok.injEq] at h
        exact h.symm
      rw [List.cons_append,run,event_eq,bind_tc_ok,ih,tail]
  rwa [history,history,ok.injEq] at steps

theorem everyPrefix (xs ys : List Flag) :
    observe xs ys = ok (verdict (state xs initial),state (xs ++ ys) initial) := by
  simp only [observe,start,bind_ok,history,resolve,accumulated]

theorem recover (xs : List Flag) :
    evaluate (xs ++ [.Symbols (toStr "report-all")]) =
      ok (.Ok ⟨if (state xs initial).allow then .Ignore else
        if (state xs initial).warn then .Warn else .Error,
        (state xs initial).allow || (state xs initial).import⟩) := by
  have words : toStr "report-all" ≠ toStr "ignore-all" ∧
      toStr "report-all" ≠ toStr "import-dynamic" := by
    simp only [Ne, CliText.same]; decide +kernel
  rw [evaluate_eq,accumulated]
  simp [state,operand,severity,verdict,selected,beq_iff_eq,words]
  split_ifs <;> simp_all

#print axioms evaluate_eq
#print axioms invalid
#print axioms accumulated
#print axioms everyPrefix
#print axioms recover

end Wasm.Undefined
