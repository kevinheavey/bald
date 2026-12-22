import ValidateMerge

/-! A retained merge span is checked against the live contents first. Only
a shorter previous section that is wholly present may be skipped. -/
open Aeneas Aeneas.Std Result bald_validate_merge
namespace MergeSpan

private theorem values (x y : List Std.U8) :
    (y.map UScalar.val).isPrefixOf (x.map UScalar.val) = decide (y <+: x) := by
  rw [Bool.eq_iff_iff,List.isPrefixOf_iff_prefix,decide_eq_true_iff]
  constructor
  · intro h
    have cut := List.prefix_iff_eq_take.mp h
    rw [List.length_map,← List.map_take] at cut
    exact List.prefix_iff_eq_take.mpr
      (List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) cut)
  · intro h; exact List.IsPrefix.map _ h

theorem prefixes (bytes section' : Slice Std.U8) :
    core.slice.Slice.starts_with core.cmp.PartialEqU8 bytes section' =
      ok (decide (section'.val <+: bytes.val)) := by
  rw [core.slice.Slice.starts_with_u8,values]

/-- The live contents settle the span, or there is nothing shorter to skip. -/
def Live (old current bytes : List Std.U8) : Prop :=
  old = [] ∨ current.length ≤ old.length ∨ current <+: bytes

theorem classified (old current bytes : Slice Std.U8) :
    prior.classify old current bytes ⦃ span =>
      (span = .CheckLive ↔ Live old.val current.val bytes.val) ∧
      (∀ n, span = .Inactive n ↔
        ¬ Live old.val current.val bytes.val ∧ old.val <+: bytes.val ∧ n.val = old.val.length) ∧
      (span = .Corrupt ↔ ¬ Live old.val current.val bytes.val ∧ ¬ old.val <+: bytes.val) ⦄ := by
  unfold prior.classify Live
  have sizes : (Slice.len current ≤ Slice.len old) ↔ current.val.length ≤ old.val.length := by
    rw [UScalar.le_equiv]; simp
  simp only [core.slice.Slice.is_empty,Slice.length,bind_ok,sizes,prefixes,List.length_eq_zero_iff]
  by_cases empty : old.val = []
  · simp [empty]
  by_cases short : current.val.length ≤ old.val.length
  · simp [empty,short]
  by_cases live : current.val <+: bytes.val
  · simp [empty,short,live]
  by_cases whole : old.val <+: bytes.val
  · simp only [empty,short,live,whole,decide_false,decide_true,Bool.false_eq_true,ite_false,ite_true,
      WP.spec_ok,or_self,not_false_eq_true,not_true_eq_false,true_and,and_false,iff_false,reduceCtorEq,
      prior.Span.Inactive.injEq,and_true]
    intro n
    constructor
    · intro e; subst e; simp
    · intro e; exact UScalar.eq_of_val_eq (by rw [e]; simp)
  · simp [empty,short,live,whole]

#print axioms classified
end MergeSpan
