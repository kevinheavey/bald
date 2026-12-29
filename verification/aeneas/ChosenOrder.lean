import ChosenRequest
import Comparisons

/-! Comparisons of Bald follow the order of what they compare, so that its sorts put requests in order. -/
open Aeneas Aeneas.Std Result bald_pe_export_merge
open PeParts (spelled)
open ParseRun (same)
open Comparisons
namespace ChosenOrder
set_option linter.unusedSimpArgs false

theorem shared {A K : Type} [LinearOrder K] {one : core.cmp.Ord A} {f : A → K} (h : Follows one.cmp f) :
    Follows (Shared0A.Insts.CoreCmpOrd one).cmp f := h

/-- Nothing comes first. -/
def first {A K : Type} (f : A → K) : Option A → WithBot K
  | none => ⊥
  | some a => (f a : WithBot K)

theorem option {A K : Type} [LinearOrder K] {one : core.cmp.Ord A} {f : A → K} (h : Follows one.cmp f) :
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

theorem text_order : Follows bstr.bstr.BStr.Insts.CoreCmpOrd.cmp fun s => spelled s.val := by
  intro a b
  refine ⟨SpelledOrder.order a.val b.val,?_,spelled_follows _ _⟩
  unfold bstr.bstr.BStr.Insts.CoreCmpOrd.cmp bstr.bstr.BStr.Insts.CoreCmpPartialOrdBStr.partial_cmp
    Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp
  simp only [bstr.bstr.BStr.as_bytes,bind_ok,bind_tc_ok,texts,core.option.Option.unwrap]
  rfl

theorem name_order : Follows bstr.bstring.BString.Insts.CoreCmpOrd.cmp fun n => spelled n.bytes.val := by
  intro a b
  refine ⟨SpelledOrder.order a.bytes.val b.bytes.val,?_,spelled_follows _ _⟩
  unfold bstr.bstring.BString.Insts.CoreCmpOrd.cmp bstr.bstring.BString.Insts.CoreCmpPartialOrdBString.partial_cmp
    Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp
  simp only [bstr.bstring.BString.as_bytes,bind_ok,bind_tc_ok,PeBytes.viewed,texts,core.option.Option.unwrap]
  rfl

#print axioms text_order
#print axioms name_order
end ChosenOrder
