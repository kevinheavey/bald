import DriverFrontRoot

namespace LinkReference.Equivalence.DriverFrontRoot
open Aeneas Aeneas.Std Result
open DriverGnuDomain (argv)
open DriverNativeArgv (Cut)
open DriverCommandInit (Reached)
open DriverOptionsFinish (PS written)
open DriverParsedState (resumed)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable {τ D R : Type} [bald_args_types.Foreign τ]
  {strip word diag banner rejected} {c : Cut D R} {r : Reached D R} {s t : PS Unit} {n : Usize}

theorem changed (h : Arrival (τ := τ) strip word diag banner rejected c r s n t) :
    c.argv.val ≠ (argv strip ["b.o","a.o"]).map CommandWords.str ∧
    c.argv ≠ DriverParseFrontRead.line (!strip) ∧
    (written (resumed t)).common.args.strip_all ≠ !strip := by
  refine ⟨?_,?_,?_⟩
  · rw [h.start.slice,DriverParseFrontRead.words]
    intro swapped
    have bad : CommandWords.str "b.o" = CommandWords.str "a.o" := by
      cases strip <;> exact Option.some.inj (congrArg List.getLast? swapped)
    rw [← CommandWords.toStr_str "b.o" (by rw [U32.max_eq]; decide),
        ← CommandWords.toStr_str "a.o" (by rw [U32.max_eq]; decide)] at bad
    have mismatch := congrArg (fun x : Str => x.val.map (fun b => b.val)) bad
    simp only [LiteralText.toStr_val] at mismatch
    exact absurd mismatch (by decide +kernel)
  · intro eq
    have lengths := congrArg (fun l : Slice Str => l.val.length) eq
    rw [h.start.slice,DriverParseFrontRead.words,DriverParseFrontRead.words,
      List.length_map,List.length_map] at lengths
    cases strip <;> revert lengths <;> decide +kernel
  · change (resumed t).common.args.strip_all ≠ !strip
    rw [h.joined.stripped]
    cases strip <;> decide

end

local instance : bald_args_types.Foreign Unit where
  function0 _ := fail .panic
  function1 _ _ := fail .panic
  function2 _ := fail .panic
  function3 _ _ := fail .panic
  function4 _ _ := fail .panic

/-- Even a native callback replacing every word would be harmless. -/
theorem witness (strip : Bool) :
    ∃ (c : Cut Nat Nat) (r : Reached Nat Nat) (s : PS Unit) (n : Usize) (t : PS Unit),
      Arrival (τ := Unit) strip (fun p _ => (toStr "-m",p))
        7 (some "banner") 12 c r s n t :=
  arrive strip _ _ _ _

#print axioms changed
#print axioms witness
end LinkReference.Equivalence.DriverFrontRoot
