import Straight
import IcfPrefilter

/-! The shared duplicate filter only ORs bits into a counter word. In the
order of the atomic updates, the second claim sees the first one. Its
earlier relaxed load can have seen an arbitrary value. -/
open Aeneas Aeneas.Std Result bald_icf_prefilter.early
namespace IcfEarly

private theorem complete (once a b before after : BitVec 64) (n : Nat) :
    let seen := once ||| a ||| before
    (seen ||| b ||| (((seen &&& once) <<< n) &&& ~~~b) ||| after) &&& (once <<< n) = once <<< n := by
  intro seen
  have covers : seen &&& once = once := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    cases h : once.getLsbD k <;> simp [seen, h]
  rw [covers]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hk, decide_true]
  cases (once <<< n).getLsbD k <;> cases b.getLsbD k <;> simp

/-- Two fetch-or claims on the same pair of counters leave both counters
shared after the second repair. Arbitrary other bits may have accumulated
before the second claim or afterwards. This includes coincident probes. -/
theorem repeated (first stale once before after : Std.U64) :
    (do
      let a ← claim first once
      let previous := a ||| before
      let b ← claim stale once
      let c ← repair previous once b
      shared (previous ||| b ||| c ||| after) once) = ok true := by
  have repair_bits (previous set : Std.U64) :
      repair previous once set = ok ⟨((previous.bv &&& once.bv) <<< 1) &&& ~~~set.bv⟩ := by
    straight [repair]
  straight [claim, shared, repair_bits]
  simp only [ok.injEq, decide_eq_true_eq, UScalar.eq_equiv_bv_eq, Straight.bvAnd, Straight.bvOr]
  exact complete _ _ _ _ _ _

/-- A worker that skips the update after observing shared counters cannot
lose that result to another worker setting additional bits. -/
theorem retained (old once other : Std.U64) (was : shared old once = ok true) :
    shared (old ||| other) once = ok true := by
  have shared_iff (w : Std.U64) : shared w once = ok true ↔ w.bv &&& (once.bv <<< 1) = once.bv <<< 1 := by
    straight [shared]
    simp only [ok.injEq, decide_eq_true_eq, UScalar.eq_equiv_bv_eq, Straight.bvAnd]
    rfl
  rw [shared_iff] at was ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have bit := congrArg (fun w : BitVec 64 => w.getLsbD k) was
  simp only [Straight.bvOr, BitVec.getLsbD_and, BitVec.getLsbD_or] at bit ⊢
  grind

#print axioms repeated
#print axioms retained

end IcfEarly
