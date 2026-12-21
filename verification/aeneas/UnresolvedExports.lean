import UnresolvedHistory
import UnresolvedSeries

/-! From an empty request through resolution and each missing export.
A bad spelling stops the run before the first diagnostic is routed. -/
open Aeneas Aeneas.Std Result unresolved
namespace Wasm.Undefined

abbrev Response := core.result.Result (Errors × List Report) Str

def collect (fs : List Flag) (b : Std.Usize) (f q : Bool) (names : List Str) (xs : Errors) :
    Result Response := do
  let answer ← evaluate fs
  match answer with
  | .Err s => ok (.Err s)
  | .Ok p =>
    let output ← events p b f q names xs
    ok (.Ok output)

theorem rejected (fs : List Flag) (b : Std.Usize) (f q : Bool) (names : List Str)
    (xs : Errors) (s : Str) (win : fs.reverse.findSome? operand = some s) (bad : ¬ recognized s) :
    collect fs b f q names xs = ok (.Err s) := by
  simp only [collect,(invalid fs s).mpr ⟨win,bad⟩,bind_ok]

theorem exports (fs : List Flag) (b : Std.Usize) (f q : Bool) (names : List Str) (xs : Errors)
    (space : ∀ p, evaluate fs = ok (.Ok p) →
      xs.val.length + (kept p.action f q b.val xs.val.length names).length ≤ Std.Usize.max) :
    let a := (selected (state fs initial)).action
    (∃ s, fs.reverse.findSome? operand = some s ∧ ¬ recognized s ∧
        collect fs b f q names xs = ok (.Err s)) ∨
      ((∀ s, fs.reverse.findSome? operand = some s → recognized s) ∧
        evaluate fs = ok (.Ok (selected (state fs initial))) ∧
        ∃ ys, collect fs b f q names xs = ok (.Ok (ys,warnings a f q names)) ∧
          ys.val = xs.val ++ kept a f q b.val xs.val.length names) := by
  intro a
  by_cases valid : ∀ s, fs.reverse.findSome? operand = some s → recognized s
  · have check : evaluate fs = ok (.Ok (selected (state fs initial))) := by
      simp only [evaluate,start,bind_ok,history,good]
      simpa [state,initial] using valid
    obtain ⟨ys,run,out⟩ := series _ _ _ _ _ xs (space _ check)
    exact .inr ⟨valid,check,ys,by simp only [collect,check,bind_ok,run,a],out⟩
  · push Not at valid
    obtain ⟨s,win,bad⟩ := valid
    exact .inl ⟨s,win,bad,rejected fs b f q names xs s win bad⟩

#print axioms rejected
#print axioms exports
end Wasm.Undefined
