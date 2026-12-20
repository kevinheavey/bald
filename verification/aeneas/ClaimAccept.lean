import ClaimCheck

/-! A pure admission test that scans all previously accepted requests.
It agrees with the ordered map, including the map returned on failure. -/
open Aeneas Aeneas.Std Result alloc.collections.btree.map claims
namespace Wasm.Claim

instance (xs a n) : Decidable (Allowed xs a n) := by
  unfold Allowed Clear
  infer_instance

def endpoint (a n : Std.U64) (h : finish a n < 2^64) : Std.U64 :=
  UScalar.ofNatCore (finish a n) h

theorem endpoint_val (a n : Std.U64) (h) : (endpoint a n h).val = finish a n :=
  UScalar.ofNatCore_val_eq _

def request (xs : Rows) (a n : Std.U64) : Option Std.U64 × Rows :=
  if h : Allowed xs a n then (some a,(a,endpoint a n h.1)::xs) else (none,xs)

theorem permuted {xs ys : Rows} (perm : xs.Perm ys) (a n : Std.U64) :
    Allowed xs a n ↔ Allowed ys a n := by
  simp only [Allowed,Clear,perm.mem_iff]

theorem accept {m : Index} (v : Valid m) (room : m.entries.length < Std.Usize.max)
    {xs : Rows} (prev : m.entries.Perm xs) (a n : Std.U64) :
    ∃ after : Index, Claimed.claim m a n = ok ((request xs a n).1,after) ∧
      Valid after ∧ after.entries.Perm (request xs a n).2 ∧
      ((request xs a n).1 = none → after = m) := by
  obtain ⟨out,run,rule⟩ := decideEnd v a n
  unfold callback at run
  cases out with
  | none =>
    have deny : ¬Allowed xs a n := fun h => rule ((permuted prev a n).mpr h)
    refine ⟨m,?_,v,?_,fun _ => rfl⟩
    · simp [Claimed.claim,reserve,run,core.option.Try.branch,core.option.FromResidual.from_residual,
        request,deny]
    · simpa [request,deny] using prev
  | some b =>
    obtain ⟨admit,endEq⟩ := rule
    have yes := (permuted prev a n).mp admit
    have positive : a.val < b.val := by rw [endEq]; unfold finish; omega
    have clear : Clear m.entries a.val b.val := by rw [endEq]; exact admit.2
    obtain ⟨after,update,valid,perm⟩ := inserted v room a b positive clear
    have eq : endpoint a n yes.1 = b :=
      UScalar.eq_of_val_eq ((endpoint_val a n yes.1).trans endEq.symm)
    unfold alloc at update
    refine ⟨after,?_,valid,?_,?_⟩
    · simp [Claimed.claim,reserve,run,core.option.Try.branch,
        Claimed.Insts.ClaimsClaimIndex.insert,update,request,yes]
    · simp only [request,dite_eq_left yes,eq]
      exact perm.trans (prev.cons _)
    · simp [request,yes]

#print axioms accept

end Wasm.Claim
