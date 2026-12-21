import KindChain
import KindJudgment
import KindLimit

/-! The worker subsequence can have any length and contain any
messages. The diagnostic budget applies once to the combined stream. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link
open core.iter.traits.iterator alloc.vec
namespace Wasm.Kind.Link

def display (e : Option Errors) (xs : List Str) : List Str :=
  match e with
  | none => xs
  | some row =>
    (if compression row.options then [toStr
      "--compress-relocations is incompatible with output debug information. Please pass --strip-debug or --strip-all"]
     else []) ++ xs ++ ((slots row).drop 1).filterMap note

theorem display_eq (e : Option Errors) (xs : List Str) : ordered e xs = display e xs := by
  cases e with
  | none =>
    simp [ordered,display,before,later,note,absent]
  | some r =>
    unfold display ordered
    cases h : compression r.options <;> simp [before,later,note,labels,h]

theorem fits (e : Option Errors) (xs : List Str) (room : xs.length + 13 ≤ Std.Usize.max) :
    (display e xs).length ≤ Std.Usize.max := by
  rw [← display_eq,ordered,List.length_append,List.length_append]
  have tail : (later e).length = 12 := by cases e <;> rfl
  have := List.length_filterMap_le note (later e)
  cases note (before e) <;> simp <;> omega

theorem together (e : Option Errors) (v : Vec Str) (room : v.val.length + 13 ≤ Std.Usize.max) :
    ∃ ys, combine e v = ok ys ∧ ys.val = display e v.val := by
  have h := Iterator.Yields.ofVec v
  obtain ⟨s,prep,ordered⟩ := workerLines Budget.input e v v.val h
  rw [display_eq] at ordered
  obtain ⟨ys,out,eq⟩ := ordered.collect (fits e v.val room)
  refine ⟨ys,?_,eq⟩
  let t : into_iter.IntoIter Str := v
  have step : IntoIteratorVec.into_iter v = ok t := rfl
  simp only [combine,step,bind_ok]
  rw [prep,bind_ok]
  exact out

theorem budget {I : Type} (it : Iterator I Str) (w : I) (xs : List Str) (run : it.Yields w xs)
    (e : Option Errors) (b : Std.Usize) (room : (display e xs).length ≤ Std.Usize.max) :
    ∃ s next, Errors.with_workers fromName it e w = ok s ∧
      limit_errors fromName (stream it) s b = ok next ∧
      (Budget.adapter (stream it)).Yields next (Budget.printed (display e xs) b.val) := by
  obtain ⟨s,h,out⟩ := workerLines it e w xs run
  rw [display_eq] at out
  obtain ⟨next,step,rest⟩ := Budget.limit (stream it) s _ b room out rfl
  exact ⟨_,_,h,step,rest⟩

#print axioms display_eq
#print axioms fits
#print axioms together
#print axioms budget
end Wasm.Kind.Link
