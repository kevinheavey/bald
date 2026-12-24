import ParseReads
import ReturnsRules

/-! The object parser returns: it does not panic, and its loops end. The proofs
go through the code from the front. `called` knows the calls that return, and
each file adds its own. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace ParseReturns

/-- The call returns a value. -/
def Returns {α : Type} (m : Result α) : Prop := ∃ r, m = ok r

theorem value {α : Type} {x : α} : Returns (ok x) := ⟨x,rfl⟩

theorem step {α β : Type} {m : Result α} {k : α → Result β} (h : Returns m) (rest : ∀ x, m = ok x → Returns (k x)) :
    Returns (Bind.bind m k) := by
  obtain ⟨x,run⟩ := h
  obtain ⟨r,done_⟩ := rest x run
  exact ⟨r,ParseRun.bind_ok.mpr ⟨x,run,done_⟩⟩

/-- A call with a specification returns. -/
theorem specified {α : Type} {m : Result α} {p : α → Prop} (h : Std.WP.spec m p) : Returns m := by
  cases m with
  | ret x => exact ⟨x,rfl⟩
  | vis e k => exact ((Std.WP.spec_vis e k).mp h).elim
  | div => exact (Std.WP.spec_div.mp h).elim

theorem branch {α ε : Type} {r : core.result.Result α ε} : Returns (core.result.Result.Insts.CoreOpsTry.branch r) := by
  cases r <;> exact ⟨_,rfl⟩

theorem try_ {α : Type} {o : Option α} : Returns (core.option.Try.branch o) := by
  cases o <;> exact ⟨_,rfl⟩

theorem residual {β ε : Type} {r} :
    Returns (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β (core.convert.FromSame ε) r) := by
  cases r with
  | Ok n => cases n
  | Err e => exact ⟨.Err e,by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩

theorem residual_option {β : Type} {r} : Returns (core.option.FromResidual.from_residual β r) := by
  cases r with
  | none => exact ⟨_,rfl⟩
  | some n => cases n

theorem map_err {α ε ε' F : Type} {inst : core.ops.function.FnOnce F ε ε'} {r : core.result.Result α ε} {f}
    (h : ∀ e, Returns (inst.call_once f e)) : Returns (core.result.Result.map_err inst r f) := by
  cases r with
  | Ok a => exact ⟨_,rfl⟩
  | Err e => obtain ⟨x,h⟩ := h e; exact ⟨.Err x,by simp [core.result.Result.map_err,h]⟩

theorem ok_or {α ε : Type} {o : Option α} {e : ε} : Returns (core.option.Option.ok_or o e) := by
  cases o <;> exact ⟨_,rfl⟩

theorem to_usize {i : Std.U64} : Returns (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from i) := by
  exact specified (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec i)

/-- Both branches of a test return. -/
theorem either {α : Type} {c : Prop} [Decidable c] {a b : Result α} (x : c → Returns a) (y : ¬c → Returns b) : Returns (if c then a else b) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact x h
  · rw [ite_eq_right h]; exact y h

/-- A loop returns if each step does, and some number goes down. -/
theorem looped {α β : Type} {body : α → Result (ControlFlow α β)} (Inv : α → Prop) (left : α → Nat)
    (runs : ∀ x, Inv x → Returns (body x)) (goes : ∀ x y, Inv x → body x = ok (.cont y) → Inv y ∧ left y < left x) :
    ∀ x, Inv x → Returns (loop body x) := by
  intro x
  induction h : left x using Nat.strongRecOn generalizing x with
  | _ n ih =>
    intro inv
    rw [loop]
    refine step (runs x inv) fun r e => ?_
    cases r with
    | cont y =>
      obtain ⟨inv',less⟩ := goes x y inv e
      exact ih _ (h ▸ less) y rfl inv'
    | done y => exact value

theorem slot_there {T : Type} {s : Slice T} {i : Std.Usize} (h : i.val < s.val.length) : Returns (Slice.index_usize s i) := by
  unfold Slice.index_usize
  rw [show s[i]? = some s.val[i.val] by simp [h]]
  exact value

theorem cell {T : Type} {n : Std.Usize} {a : Std.Array T n} {i : Std.Usize} (h : i.val < n.val) : Returns (Array.index_usize a i) := by
  unfold Array.index_usize
  rw [show a[i]? = some (a.val[i.val]'(by simpa using h)) by simp [h]]
  exact value

theorem plus {t} {a b : UScalar t} (h : a.val + b.val ≤ UScalar.max t) : Returns (a + b) := specified (UScalar.add_spec h)

theorem minus {t} {a b : UScalar t} (h : b.val ≤ a.val) : Returns (a - b) := specified (UScalar.sub_spec h)

theorem times {t} {a b : UScalar t} (h : a.val * b.val ≤ UScalar.max t) : Returns (a * b) := specified (UScalar.mul_spec h)

theorem range {T : Type} {s : Slice T} {r : core.ops.range.Range Std.Usize} (a : r.start.val ≤ r.end.val) (b : r.end.val ≤ s.val.length) :
    Returns (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s r) := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index]
  split
  · exact value
  · rename_i no
    exact (no ⟨a,b⟩).elim

/-- `any` over a slice returns if the test does. -/
theorem any {T P : Type} {pred : core.ops.function.FnMut P T Bool} (h : ∀ p x, Returns (pred.call_mut p x))
    {it : core.slice.iter.Iter T} {p} : Returns (core.slice.iter.IteratorSliceIter.any pred it p) := by
  unfold core.slice.iter.IteratorSliceIter.any core.iter.traits.iterator.Iterator.any.default
  refine step ?_ fun _ _ => value
  unfold core.iter.traits.iterator.Iterator.find.default
  have next (it : core.slice.iter.Iter T) : Returns ((core.iter.traits.iterator.IteratorSliceIter T).next it) := by
    simp only [core.slice.iter.IteratorSliceIter.next]
    split <;> exact value
  refine looped (fun _ => True) (fun a => a.1.slice.val.length - a.1.i) ?_ ?_ _ trivial
  · rintro ⟨it,p⟩ _
    refine step (next it) fun r _ => ?_
    obtain ⟨o,it'⟩ := r
    cases o with
    | none => exact value
    | some x =>
      refine step (h p x) fun r _ => ?_
      obtain ⟨b,q⟩ := r
      show Returns (if b = true then _ else _)
      split <;> exact value
  · rintro ⟨it,p⟩ y _ run
    refine ⟨trivial,?_⟩
    dsimp only at run
    peel run with r step
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨x,rfl,here,rfl⟩ := ParseRun.take_ok step
    · cases ParseRun.same run
    peel run with r call
    obtain ⟨b,q⟩ := r
    obtain ⟨_,run⟩ | ⟨_,run⟩ := ParseRun.tested run
    · cases ParseRun.same run
    · cases ParseRun.same run
      have := (List.getElem?_eq_some_iff.mp here).1
      dsimp only at *
      omega

/-- A call that returns. Each file adds rules for its functions. -/
syntax "called" : tactic
macro_rules | `(tactic| called) => `(tactic| (simp only [returns]; done))
macro_rules | `(tactic| called) => `(tactic| assumption)
macro_rules | `(tactic| called) => `(tactic| exact ParseReturns.map_err fun _ => ParseReturns.value)
macro_rules | `(tactic| called) => `(tactic| exact ParseReturns.value)
attribute [returns ↓] to_usize ok_or residual residual_option try_ branch

/-- Go over one call and name what it returns. -/
macro "over " x:ident e:ident : tactic => `(tactic| (refine ParseReturns.step (by called) fun $x $e => ?_; try dsimp only))

/-- Go through code whose calls all return, whatever they return. -/
macro "through" : tactic =>
  `(tactic| repeat' first
      | with_reducible exact ParseReturns.value
      | (with_reducible_and_instances refine ParseReturns.step ParseReturns.branch fun cf _ => ?_; rcases cf with _ | _ <;> dsimp only)
      | (with_reducible_and_instances refine ParseReturns.step ParseReturns.try_ fun cf _ => ?_; rcases cf with _ | _ <;> dsimp only)
      | (with_reducible_and_instances refine ParseReturns.step ?_ fun _ _ => ?_; focus called)
      | with_reducible_and_instances refine ParseReturns.either (fun _ => ?_) (fun _ => ?_)
      | (with_reducible_and_instances refine ParseReturns.step ?_ fun _ _ => ?_)
      | called
      | with_reducible_and_instances refine ParseReturns.map_err fun _ => ?_
      | (casesm _ × _; first | dsimp only [Aeneas.Std.uncurry] | dsimp only)
      | dsimp only
      | refine ParseReturns.either (fun _ => ?_) (fun _ => ?_)
      | split)

end ParseReturns

open ParseRun ParseReturns

/-- The call returns a value that has the property. -/
def Yields {α : Type} (m : Result α) (P : α → Prop) : Prop := ∃ r, m = ok r ∧ P r

namespace Yields
variable {α β : Type} {P : α → Prop}

theorem value {x : α} (h : P x) : Yields (ok x) P := ⟨x,rfl,h⟩

theorem step {m : Result β} {k : β → Result α} (h : Returns m) (rest : ∀ x, m = ok x → Yields (k x) P) : Yields (Bind.bind m k) P := by
  obtain ⟨x,run⟩ := h
  obtain ⟨r,done_,good⟩ := rest x run
  exact ⟨r,bind_ok.mpr ⟨x,run,done_⟩,good⟩

theorem next {Q : β → Prop} {m : Result β} {k : β → Result α} (h : Yields m Q) (rest : ∀ x, m = ok x → Q x → Yields (k x) P) :
    Yields (Bind.bind m k) P := by
  obtain ⟨x,run,is⟩ := h
  obtain ⟨r,done_,good⟩ := rest x run is
  exact ⟨r,bind_ok.mpr ⟨x,run,done_⟩,good⟩

theorem either {c : Prop} [Decidable c] {a b : Result α} (x : c → Yields a P) (y : ¬c → Yields b P) : Yields (if c then a else b) P := by
  by_cases h : c
  · rw [ite_eq_left h]; exact x h
  · rw [ite_eq_right h]; exact y h

theorem returns {m : Result α} (h : Yields m P) : Returns m := h.imp fun _ h => h.1

/-- A loop whose steps return, keep an invariant and lower a number returns a value with the property. -/
theorem loops {γ : Type} {body : γ → Result (ControlFlow γ α)} (Inv : γ → Prop) (left : γ → Nat)
    (goes : ∀ x, Inv x → Yields (body x) fun r => match r with | .cont y => Inv y ∧ left y < left x | .done z => P z) :
    ∀ x, Inv x → Yields (loop body x) P := by
  intro x
  induction h : left x using Nat.strongRecOn generalizing x with
  | _ n ih =>
    intro inv
    rw [loop]
    refine next (goes x inv) fun r _ is => ?_
    cases r with
    | cont y => exact ih _ (h ▸ is.2) y rfl is.1
    | done y => exact value is

/-- Go through a program whose calls return. What is left are the claims about the values at its ends, and calls that need a reason. -/
macro "yields" : tactic =>
  `(tactic| repeat' first
      | with_reducible refine Yields.value ?_
      | ((with_reducible_and_instances refine Yields.step ParseReturns.branch fun cf _ => ?_); rcases cf with _ | _ <;> dsimp only)
      | ((with_reducible_and_instances refine Yields.step ?_ fun _ _ => ?_); focus first | called | (through; done))
      | with_reducible_and_instances refine Yields.either (fun _ => ?_) (fun _ => ?_)
      | dsimp only [Aeneas.Std.uncurry]
      | split)

/-- The next call has a known value. -/
macro "known" : tactic => `(tactic| (refine Yields.step ⟨_,rfl⟩ fun _ run => ?_; cases ParseRun.same run; try dsimp only))

end Yields
