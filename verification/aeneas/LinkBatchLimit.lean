import LinkBatchSkips
import LinkKeyGuards

/-! The local limit depends on the number of distinct spellings in
each shard, which need not be balanced. Count each selected spelling
once even when it occurs in many files or through many retained keys. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve LinkLayout
namespace LinkReference.Batch
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192

def loadOf (d : NameData) (r : Request) (j : Job) (i : Nat) :=
  ((spellings r j).dedup.filter fun x => Keys.shardIndex (d.hash x) == i).length

def FitsShards (d : NameData) (r : Request) (j : Job) :=
  ∀ i < 16, loadOf d r j i ≤ 2^28

variable {d : NameData} {n : Std.Usize} {ns : Keys.Widths} {r : Request} {j : Job}
    {select : SelectorFn} {l : Layout} {out : ByteArray}

theorem GatheredImage.shard_size (img : GatheredImage d n ns select r j l out)
    (faith : d.Faithful n r j) {i : Nat} {s : Keys.Shard}
    (hit : ((workers d n ns r j).map Keys.Work.shard)[i]? = some s) :
    loadOf d r j i = s.size := by
  have count := Keys.shard_total (img.contents.trans faith.permutation) hit
  rw [List.filter_map,List.length_map] at count
  exact count

theorem GatheredImage.worker_checks (img : GatheredImage d n ns select r j l out)
    (ready : prepare r = .ok j) (host : Binding.InMemory r) (data : NameTable d n ns r j)
    {rs : List Keys.ShardCounts}
    (call : Keys.prepareAll (Keys.joinedBytes n (occurrenceLabels d n r j))
      (occurrenceLabels d n r j) ns = ok rs) :
    (∀ i x, rs[i]? = some x → Keys.Prepared x ∧ Keys.width x = loadOf d r j i ∧
      Keys.localCheck x = ok (decide (loadOf d r j i ≤ 2^28))) ∧
    (FitsShards d r j → rs.mapM Keys.guardCount = ok rs) ∧
    (¬FitsShards d r j → rs.mapM Keys.guardCount = fail .panic) := by
  have len : (Keys.joinedBytes n (occurrenceLabels d n r j)).val.length = Keys.extent ns*64 := by
    simp [Keys.joinedBytes,Keys.barrier,data.aligned]
  rw [Keys.prepare_all len] at call
  have part := data.partition ready host
  have exactCount : ∀ i x, rs[i]? = some x →
      Keys.Prepared x ∧ Keys.width x = loadOf d r j i ∧ Keys.width x < 2^32 := by
    intro i x hit
    obtain ⟨atShard,good,small⟩ := Keys.prepared_counts part.valid call hit
    exact ⟨good,good.width_eq.trans (img.shard_size data.toFaithful atShard).symm,small⟩
  have size : rs.length = 16 := by
    obtain ⟨xs,done,same,_⟩ := Keys.all_prepared part.valid
    have eq := Result.ok_injective (done.symm.trans call)
    subst xs
    have h := congrArg List.length same
    rw [List.length_map,List.length_map,← part.length] at h
    simpa [emptyBases] using h
  have safe : ∀ x ∈ rs, Keys.width x < 2^32 := by
    intro x mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    exact (exactCount i x hit).2.2
  have iffFits : Keys.within rs ↔ FitsShards d r j := by
    constructor
    · intro ok i lt
      have hit := List.getElem?_eq_getElem (show i < rs.length by omega)
      rw [← (exactCount _ _ hit).2.1]
      exact ok _ (List.mem_of_getElem? hit)
    · intro fit x mem
      obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
      rw [(exactCount _ _ hit).2.1]
      exact fit i (by rw [← size]; exact (List.getElem?_eq_some_iff.mp hit).1)
  refine ⟨?_,?_⟩
  · intro i x hit
    obtain ⟨prepared,count,small⟩ := exactCount i x hit
    exact ⟨prepared,count,by rw [Keys.local_check x small,count]⟩
  · rw [← iffFits]
    exact Keys.guard_counts rs safe

end LinkReference.Batch
