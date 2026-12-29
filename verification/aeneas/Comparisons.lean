import ParLaws
import ParseRun
import SpelledOrder
import Mathlib.Data.String.Basic
import Mathlib.Order.Prod.Lex.Basic

/-! Comparisons that follow the order of what they compare, so that sorts put things in order. -/
open Aeneas Aeneas.Std Result
open PeParts (spelled)
open ParseRun (same)
namespace Comparisons
set_option linter.unusedSimpArgs false

/-- `cmp` always returns, and compares as `f` does. -/
def Follows {T L : Type} [LinearOrder L] (cmp : T → T → Result Ordering) (f : T → L) : Prop :=
  ∀ a b, ∃ o, cmp a b = ok o ∧ (o = .lt ↔ f a < f b) ∧ (o = .eq ↔ f a = f b)

theorem Follows.sorts {T L : Type} [LinearOrder L] {cmp : T → T → Result Ordering} {f : T → L} (h : Follows cmp f) (l : List T) :
    bald_par.sort.Order cmp l fun a b => decide (f a < f b) := by
  refine ⟨fun a _ b _ => ?_,fun a _ b _ less => ?_,fun a _ b _ c _ one two => ?_⟩
  · obtain ⟨o,run,is,_⟩ := h a b
    exact ⟨o,run,by simpa using is⟩
  · simp only [decide_eq_true_eq,decide_eq_false_iff_not] at less ⊢
    exact not_lt.mpr less.le
  · simp only [decide_eq_false_iff_not,not_lt] at one two ⊢
    exact one.trans two

/-- What an unstable sort returns. -/
theorem Follows.sorted {T L : Type} [LinearOrder L] {cmp : T → T → Result Ordering} {f : T → L} (h : Follows cmp f) {s out : Slice T}
    (ran : bald_par.sort.unstable cmp s = ok out) : out.val.Perm s.val ∧ out.val.Pairwise fun a b => f a ≤ f b := by
  obtain ⟨o,run,perm,order⟩ := ParLaws.unstable_ok (h.sorts s.val)
  cases same (ran.symm.trans run)
  exact ⟨perm,order.imp fun h => by simpa using h⟩

theorem Follows.pair {A B K L : Type} [LinearOrder K] [LinearOrder L] {one : core.cmp.Ord A} {two : core.cmp.Ord B} {f : A → K} {g : B → L}
    (h : Follows one.cmp f) (k : Follows two.cmp g) : Follows (core.tuple.OrdPair.cmp one two) fun p => toLex (f p.1,g p.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  obtain ⟨o,run,less,eq⟩ := h a c
  obtain ⟨u,run',less',eq'⟩ := k b d
  simp only [core.tuple.OrdPair.cmp,run,bind_tc_ok,Prod.Lex.toLex_lt_toLex,toLex_inj,Prod.mk.injEq]
  cases o with
  | eq =>
    have := eq.mp rfl
    exact ⟨u,run',by simp [less',this],by simp [eq',this]⟩
  | lt =>
    have := less.mp rfl
    exact ⟨.lt,rfl,by simp [this],by simp [this.ne]⟩
  | gt =>
    have no : ¬f a < f c := fun h => by simpa using less.mpr h
    have no' : ¬f a = f c := fun h => by simpa using eq.mpr h
    exact ⟨.gt,rfl,by simp [no,no'],by simp [no']⟩

/-- What a stable sort returns. -/
theorem Follows.arranged {T L : Type} [LinearOrder L] {cmp : T → T → Result Ordering} {f : T → L} (h : Follows cmp f) {s out : Slice T}
    (ran : bald_par.sort.stable cmp s = ok out) : out.val.Perm s.val := by
  obtain ⟨o,run,is⟩ := ParLaws.stable_ok (h.sorts s.val)
  cases same (ran.symm.trans run)
  rw [is]
  exact List.mergeSort_perm _ _

/-- Names in order are bytes in order. -/
theorem spelled_follows (x y : List Std.U8) : (SpelledOrder.order x y = .lt ↔ spelled x < spelled y) ∧
    (SpelledOrder.order x y = .eq ↔ spelled x = spelled y) :=
  ⟨SpelledOrder.order_lt x y,(SpelledOrder.order_eq x y).trans ⟨congrArg spelled,SpelledOrder.spelled_inj⟩⟩

#print axioms Follows.sorted
#print axioms Follows.arranged
#print axioms Follows.pair
end Comparisons
