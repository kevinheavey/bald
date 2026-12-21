import KindWorkers

/-! Apply the output switches before entry selection, then run the
worker and policy diagnostics under one error limit. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link
open core.iter.traits.iterator
namespace Wasm.Kind.Link

def process (xs : List Flag) (o : LinkOptions) (t : table.Configured) : Result Verdict := do
  let q ← kind.init
  let output ← run xs q
  prepare o output t

def conflict (o : LinkOptions) (q : Requests) (t : table.Configured) : Option Errors :=
  if (conditions o q (ambiguous t)).any id then some ⟨o,q,ambiguous t⟩ else none

theorem afterSwitches (xs : List Flag) (o : LinkOptions) (t : table.Configured)
    (text : valid o.entry) :
    let q := state xs empty
    ∃ result, process xs o t = ok result ∧ core.result.Result.err result = ok (conflict o q t) ∧
      (∀ v, result = .Ok v → Success o q t v) := by
  intro q
  rw [process,start,bind_ok,history,bind_ok]
  rcases judgment o q t text with ⟨silent,v,done,out⟩ | ⟨active,e,done,_⟩
  · exact ⟨_,done,by rw [conflict,silent]; rfl,by simpa⟩
  · refine ⟨.Err ⟨o,q,ambiguous t⟩,?_,by rw [conflict,active]; rfl,by simp⟩
    change prepare o q t = _
    rw [validate,verdict,← Link.active,ite_eq_left active]

theorem link {I : Type} (it : Iterator I Str) (w : I) (xs : List Str)
    (worker : it.Yields w xs) (room : xs.length + 13 ≤ Std.Usize.max)
    (switches : List Flag) (o : LinkOptions) (t : table.Configured) (text : valid o.entry)
    (b : Std.Usize) :
    let q := state switches empty
    ∃ result e s next, process switches o t = ok result ∧ core.result.Result.err result = ok e ∧
      e = conflict o q t ∧ (∀ v, result = .Ok v → Success o q t v) ∧
      Errors.with_workers fromName it e w = ok s ∧
      limit_errors fromName (stream it) s b = ok next ∧
      (Budget.adapter (stream it)).Yields next (Budget.printed (display e xs) b.val) := by
  obtain ⟨result,h,eq,valid⟩ := afterSwitches switches o t text
  obtain ⟨s,next,workers,limited,lines⟩ := budget it w xs worker
    (conflict o (state switches empty) t) b (fits _ xs room)
  exact ⟨result,_,s,next,h,eq,rfl,valid,workers,limited,lines⟩

#print axioms afterSwitches
#print axioms link

end Wasm.Kind.Link
