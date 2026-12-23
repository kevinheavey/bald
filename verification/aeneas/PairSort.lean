import Straight

/-! `sort_unstable` on pairs of `u64`. Equal pairs are identical, so the order of ties does not matter. -/
open Aeneas Aeneas.Std Result
namespace PairSort

set_option linter.unusedSimpArgs false

abbrev Pair := Std.U64 × Std.U64

/-- The strict order of pairs. -/
def below (a b : Pair) : Bool := decide (a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ a.2.val < b.2.val)

/-- The strict order, as the pair's own method answers it. -/
theorem pair_lt (a b : Pair) :
    core.tuple.PartialOrdPair.lt core.cmp.OrdU64.partialOrdInst core.cmp.OrdU64.partialOrdInst a b = ok (below a b) := by
  have part (x y : Std.U64) : core.cmp.impls.PartialOrdU64.partial_cmp x y = some (compare x.val y.val) := rfl
  obtain ⟨a,s⟩ := a
  obtain ⟨b,t⟩ := b
  simp only [core.tuple.PartialOrdPair.lt,below,liftFun2,lift,part,bind_ok,core.cmp.impls.PartialOrdU64.lt]
  rcases Nat.lt_trichotomy a.val b.val with h | h | h
  · simp [Nat.compare_eq_lt.mpr h,h]
  · simp [Nat.compare_eq_eq.mpr h,h]
  · simp [Nat.compare_eq_gt.mpr h,show ¬ a.val < b.val by omega,show ¬ a.val = b.val by omega]

/-- The same order, from the default method. -/
theorem pair_lt_default (a b : Pair) : core.cmp.PartialOrd.lt_body
    (core.tuple.PartialOrdPair.partial_cmp core.cmp.OrdU64.partialOrdInst core.cmp.OrdU64.partialOrdInst) a b = ok (below a b) := by
  have part (x y : Std.U64) : core.cmp.impls.PartialOrdU64.partial_cmp x y = some (compare x.val y.val) := rfl
  obtain ⟨a,s⟩ := a
  obtain ⟨b,t⟩ := b
  simp only [core.cmp.PartialOrd.lt_body,core.tuple.PartialOrdPair.partial_cmp,below,liftFun2,lift,part,bind_ok,bind_tc_ok]
  rcases Nat.lt_trichotomy a.val b.val with h | h | h
  · simp [Nat.compare_eq_lt.mpr h,h]
  · rcases Nat.lt_trichotomy s.val t.val with k | k | k
    · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_lt.mpr k,h,k]
    · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_eq.mpr k,h,k]
    · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_gt.mpr k,h,show ¬ s.val < t.val by omega]
  · simp [Nat.compare_eq_gt.mpr h,show ¬ a.val < b.val by omega,show ¬ a.val = b.val by omega]

theorem below_order : (∀ a b, below a b = true → below b a = false) ∧
    (∀ a b c, below b a = false → below c b = false → below c a = false) := by
  constructor
  · intro a b h; simp only [below,decide_eq_true_eq,decide_eq_false_iff_not] at *; omega
  · intro a b c h g; simp only [below,decide_eq_false_iff_not] at *; omega

/-- For any dictionary with that order, whichever way it defines `lt`. -/
theorem sorted (ord : core.cmp.Ord Pair) (lt : ∀ a b, ord.partialOrdInst.lt a b = ok (below a b)) (s : Slice Pair) :
    ∃ out, core.slice.Slice.sort_unstable ord s = ok out ∧ out.val.Perm s.val ∧ out.val.Pairwise fun a b => below b a = false :=
  Straight.result (core.slice.Slice.sort_unstable.spec ord s below ⟨lt,below_order⟩)

/-- In particular the first fields ascend. -/
theorem sorts (ord : core.cmp.Ord Pair) (lt : ∀ a b, ord.partialOrdInst.lt a b = ok (below a b)) (s : Slice Pair) :
    ∃ out, core.slice.Slice.sort_unstable ord s = ok out ∧ out.val.Perm s.val ∧ out.val.Pairwise fun a b => a.1.val ≤ b.1.val := by
  obtain ⟨out,run,perm,order⟩ := sorted ord lt s
  refine ⟨out,run,perm,order.imp fun {a b} h => ?_⟩
  simp only [below,decide_eq_false_iff_not] at h
  omega

end PairSort
