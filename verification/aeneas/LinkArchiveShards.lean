import ArchivePolicy
import LinkArchiveCapacity

/-! The Rust policy chooses the whole archive's shard count from
the number of definitions, independently of the worker count. -/
open Aeneas Aeneas.Std Result ArchivePolicy.extraction
namespace LinkReference.Archive
set_option maxHeartbeats 2600000

def shardCount (definitions : Std.Usize) : Result Std.Usize := do
  let policy ← PRODUCTION
  ExtractionPolicy.impl.lazy_shards 16#usize policy definitions

private theorem shifted (x : Std.Usize) (n : Std.I32) (lo : 0 ≤ n.val) (hi : n.val < 32) :
    ∃ v, x <<< n = ok v ∧ v.val = (x.val * 2^n.val.toNat) % 2^UScalarTy.Usize.numBits := by
  have bound : n.val.toNat < UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h] <;> omega
  change ∃ v, UScalar.shiftLeft_IScalar x n = ok v ∧ _
  rw [UScalar.shiftLeft_IScalar,ite_eq_left lo,UScalar.shiftLeft,ite_eq_left bound]
  refine ⟨_,rfl,?_⟩
  change (x.bv <<< n.val.toNat).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  rfl

theorem shard_count (n : Std.Usize) :
    shardCount n = ok (if n.val < 16384 then 1#usize else 16#usize) := by
  obtain ⟨a,ha,eq⟩ := shifted 1#usize 14#i32 (by decide) (by decide)
  obtain ⟨_,hb,_⟩ := shifted 8#usize 20#i32 (by decide) (by decide)
  obtain ⟨_,hc,_⟩ := shifted 4#usize 10#i32 (by decide) (by decide)
  obtain ⟨_,hd,_⟩ := shifted 1#usize 16#i32 (by decide) (by decide)
  have val : a.val = 16384 := by
    rw [eq]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  simp only [shardCount,PRODUCTION,ha,hb,hc,hd,bind_ok,ExtractionPolicy.impl.lazy_shards]
  change (if n.val ≥ a.val then ok 16#usize else ok 1#usize) = _
  rw [val]
  split <;> split <;> first | rfl | omega

end LinkReference.Archive
