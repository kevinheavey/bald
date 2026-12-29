import ChosenRequest
import Mathlib.Data.String.Basic
import ParLaws
import ParseRun

/-! Comparisons of Bald follow the order of what they compare, so that its sorts put requests in order. -/
open Aeneas Aeneas.Std Result bald_pe_export_merge
open PeParts (spelled)
open ParseRun (same)
namespace ChosenOrder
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

theorem Follows.shared {A K : Type} [LinearOrder K] {one : core.cmp.Ord A} {f : A → K} (h : Follows one.cmp f) :
    Follows (Shared0A.Insts.CoreCmpOrd one).cmp f := h

/-- Nothing comes first. -/
def first {A K : Type} (f : A → K) : Option A → WithBot K
  | none => ⊥
  | some a => (f a : WithBot K)

theorem Follows.option {A K : Type} [LinearOrder K] {one : core.cmp.Ord A} {f : A → K} (h : Follows one.cmp f) :
    Follows (core.option.Option.Insts.CoreCmpOrd one).cmp (first f) := by
  rintro (_ | a) (_ | b)
  · exact ⟨.eq,rfl,by simp,by simp⟩
  · exact ⟨.lt,rfl,by simp [first],by simp [first]⟩
  · exact ⟨.gt,rfl,by simp [first],by simp [first]⟩
  · obtain ⟨o,run,less,eq⟩ := h a b
    exact ⟨o,run,less.trans WithBot.coe_lt_coe.symm,eq.trans WithBot.coe_inj.symm⟩

theorem number_order : Follows core.cmp.OrdU16.cmp fun n => n.val := by
  intro a b
  refine ⟨compare a.val b.val,?_,Nat.compare_eq_lt,Nat.compare_eq_eq⟩
  rfl

private theorem texts : ∀ x y : List Std.U8, Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp.go core.cmp.PartialOrdU8 x y =
    ok (some (SpelledOrder.order x y))
  | [],[] => rfl
  | [],_ :: _ => rfl
  | _ :: _,[] => rfl
  | a :: x,b :: y => by
    have one : core.cmp.impls.PartialOrdU8.partial_cmp a b = some (compare a.val b.val) := rfl
    simp only [Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp.go,one,bind_ok,SpelledOrder.order]
    by_cases eq : a = b
    · subst eq
      simp only [Nat.compare_eq_eq.mpr rfl,ite_true]
      exact texts x y
    · have ne : a.val ≠ b.val := fun h => eq (by scalar_tac)
      simp [Nat.compare_eq_eq,ne,eq]

private theorem follows (x y : List Std.U8) : (SpelledOrder.order x y = .lt ↔ spelled x < spelled y) ∧
    (SpelledOrder.order x y = .eq ↔ spelled x = spelled y) :=
  ⟨SpelledOrder.order_lt x y,(SpelledOrder.order_eq x y).trans ⟨congrArg spelled,SpelledOrder.spelled_inj⟩⟩

theorem text_order : Follows bstr.bstr.BStr.Insts.CoreCmpOrd.cmp fun s => spelled s.val := by
  intro a b
  refine ⟨SpelledOrder.order a.val b.val,?_,follows _ _⟩
  unfold bstr.bstr.BStr.Insts.CoreCmpOrd.cmp bstr.bstr.BStr.Insts.CoreCmpPartialOrdBStr.partial_cmp
    Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp
  simp only [bstr.bstr.BStr.as_bytes,bind_ok,bind_tc_ok,texts,core.option.Option.unwrap]
  rfl

theorem name_order : Follows bstr.bstring.BString.Insts.CoreCmpOrd.cmp fun n => spelled n.bytes.val := by
  intro a b
  refine ⟨SpelledOrder.order a.bytes.val b.bytes.val,?_,follows _ _⟩
  unfold bstr.bstring.BString.Insts.CoreCmpOrd.cmp bstr.bstring.BString.Insts.CoreCmpPartialOrdBString.partial_cmp
    Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp
  simp only [bstr.bstring.BString.as_bytes,bind_ok,bind_tc_ok,PeBytes.viewed,texts,core.option.Option.unwrap]
  rfl

#print axioms Follows.sorted
#print axioms Follows.pair
#print axioms text_order
#print axioms name_order
end ChosenOrder
