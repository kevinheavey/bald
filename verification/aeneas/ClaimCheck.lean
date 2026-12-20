import ClaimInsert
import Claims

/-! The exclusive upper bound used by the Rust map query is the end of
the request, including the one byte occupied by a zero-length symbol. -/
open Aeneas Aeneas.Std Result alloc.collections.btree.map claims
namespace Wasm.Claim

def finish (a n : Std.U64) := a.val + max n.val 1

def Allowed (xs : Rows) (a n : Std.U64) :=
  finish a n < 2^64 ∧ Clear xs a.val (finish a n)

theorem lookup {m : Index} (v : Valid m) (a stop : Std.U64) :
    ∃ prev, Claimed.Insts.ClaimsClaimIndex.preceding_end m stop = ok prev ∧
      (Before prev a.val ↔ Clear m.entries a.val stop.val) := by
  obtain ⟨l,h,r,cut,run,_⟩ := BTreeMap.boundary alloc compares m stop v.ordered v.fresh v.size
  refine ⟨_,?_,predecessor v cut a.val⟩
  unfold Claimed.Insts.ClaimsClaimIndex.preceding_end
  unfold alloc at run
  rw [run]
  cases last : l.getLast? with
  | none => simp [Range.next_back,last,core.option.Option.map]
  | some e =>
    cases e
    simp [Range.next_back,last,core.option.Option.map,
      ClaimIndexClaimed.preceding_end.closure.Insts.CoreOpsFunctionFnOnceTuplePairShared1U64Shared2U64U64.call_once]

abbrev callback :=
  reserve.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64 Claimed.Insts.ClaimsClaimIndex

theorem limit (n : Std.U64) :
    (core.cmp.impls.OrdU64.max n 1#u64).val = max n.val 1 := by
  unfold core.cmp.impls.OrdU64.max
  split <;> scalar_tac

theorem decideEnd {m : Index} (v : Valid m) (a n : Std.U64) :
    ∃ out, claim_end callback a n m = ok out ∧
      match out with
      | none => ¬ Allowed m.entries a n
      | some b => Allowed m.entries a n ∧ b.val = finish a n := by
  have spec := Std.U64.checked_add_bv_spec a (core.cmp.impls.OrdU64.max n 1#u64)
  cases add : Std.U64.checked_add a (core.cmp.impls.OrdU64.max n 1#u64) with
  | none =>
    rw [add,limit] at spec
    refine ⟨none,?_,?_⟩
    · simp [claim_end,lift,add,core.option.Try.branch,core.option.FromResidual.from_residual]
    · intro possible
      have enough := possible.1
      unfold finish at enough
      scalar_tac
  | some b =>
    rw [add] at spec
    have endEq : b.val = finish a n := by rw [spec.2.1,limit]; rfl
    have possible : finish a n < 2^64 := by rw [← endEq]; scalar_tac
    obtain ⟨prev,found,rule⟩ := lookup v a b
    have reach : reserve.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once
        Claimed.Insts.ClaimsClaimIndex m b = ok prev := found
    have iff : Before prev a.val ↔ Allowed m.entries a n := by
      rw [Allowed, and_iff_right possible, ← endEq]
      exact rule
    simp only [claim_end,lift,add,bind_ok,core.option.Try.branch,reach]
    cases prev with
    | none =>
      refine ⟨some b,by simp [core.option.Option.is_some_and],(iff.mp (by simp [Before])),endEq⟩
    | some p =>
      simp only [core.option.Option.is_some_and,
        claim_end.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,bind_ok]
      by_cases overlap : a.val < p.val
      · refine ⟨none,by simp [overlap],?_⟩
        intro admit
        have := iff.mpr admit p rfl
        scalar_tac
      · refine ⟨some b,by simp [overlap],iff.mp ?_,endEq⟩
        simpa [Before] using (show p.val ≤ a.val by scalar_tac)

#print axioms lookup
#print axioms decideEnd

end Wasm.Claim
