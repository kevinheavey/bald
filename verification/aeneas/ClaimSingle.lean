import ClaimHistory

/-! An endpoint equal to the stored start excludes that key. Even the
last addressable byte can be claimed by a zero-length segment. -/
open Aeneas Aeneas.Std Result alloc.collections.btree.map claims
namespace Wasm.Claim

private theorem previous (a b q : Std.U64) :
    preceding ⟨[(a,b)],true⟩ q = ok (if a.val < q.val then some b else none) := by
  simp only [preceding,Claimed.Insts.ClaimsClaimIndex.preceding_end,BTreeMap.range,
    core.ops.range.BoundsRangeTo.start_bound,core.ops.range.BoundsRangeTo.end_bound,
    validate,between,core.borrow.Borrow.Blanket.borrow,above,below,bind_ok]
  rcases Nat.lt_trichotomy a.val q.val with lt|eq|gt
  · simp [Nat.compare_eq_lt.mpr lt,lt,Range.next_back,core.option.Option.map,
      ClaimIndexClaimed.preceding_end.closure.Insts.CoreOpsFunctionFnOnceTuplePairShared1U64Shared2U64U64.call_once]
  · simp [eq,Range.next_back,core.option.Option.map]
  · simp [Nat.compare_eq_gt.mpr gt,Nat.not_lt.mpr gt.le,Range.next_back,core.option.Option.map]

theorem exclusive (a n q : Std.U64) (fits : finish a n < 2^64) :
    ∃ m : Index, (do let index ← empty; Claimed.claim index a n) = ok (some a,m) ∧
      preceding m q = ok (if a.val < q.val then some (endpoint a n fits) else none) := by
  obtain ⟨m,run,v,perm,_⟩ := accept initial.2 (by simp; scalar_tac)
    (xs := []) (List.Perm.refl _) a n
  have admit : Allowed [] a n := ⟨fits,by simp [Clear]⟩
  simp only [request,dite_eq_left admit] at run perm
  have one : m.entries = [(a,endpoint a n fits)] := List.perm_singleton.mp perm
  have allocated : m.allocated = true := by
    cases h : m.allocated
    · have e := v.fresh h
      rw [one] at e
      contradiction
    · rfl
  refine ⟨m,by rw [initial.1,bind_ok]; exact run,?_⟩
  have eq : m = ⟨[(a,endpoint a n fits)],true⟩ := by rw [← one,← allocated]
  rw [eq]
  exact previous _ _ _

#print axioms exclusive

end Wasm.Claim
