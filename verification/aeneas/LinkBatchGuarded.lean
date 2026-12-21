import LinkBatchLimit

/-! Both writers can use the result of guarded numbering, including
a completely full shard. If any shard exceeds its limit the replay
panics before the global prefix sum. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve LinkLayout
namespace LinkReference.Batch
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

variable {d : NameData} {n : Std.Usize} {ns : Keys.Widths} {r : Request} {j : Job}
    {select : SelectorFn} {l : Layout} {out : ByteArray}

theorem FitsShards.of_total (d : NameData) (small : (spellings r j).dedup.length ≤ 2^28) :
    FitsShards d r j := fun _ _ => (List.length_filter_le ..).trans small

theorem GatheredImage.local_fits (img : GatheredImage d n ns select r j l out)
    (data : NameTable d n ns r j) (fits : FitsShards d r j) {i : Nat} {s : Keys.Shard}
    (hit : ((workers d n ns r j).map Keys.Work.shard)[i]? = some s)
    {x : Keys.Name} (mem : s.Occurs x) : s.ordinal x < 2^28 := by
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  rw [List.length_map,workers,Keys.plan,(Keys.dimensions ..).1,data.shards] at bound
  exact (Keys.Shard.bound mem).trans_le ((img.shard_size data.toFaithful hit).symm.trans_le (fits i bound))

theorem GatheredImage.guarded (img : GatheredImage d n ns select r j l out)
    (ready : prepare r = .ok j) (host : Binding.InMemory r) (data : NameTable d n ns r j)
    (fits : FitsShards d r j) :
    ∃ fs, ∃ counts : Slice Keys.ShardCounts, ∃ total bs, ∃ t : Keys.Table,
      SortedFiles d r j fs ∧ MaskedReads d n ns r j fs ∧
      Keys.guardedRanges (Keys.joinedBytes n (occurrenceLabels d n r j))
        (occurrenceLabels d n r j) ns = ok counts.val ∧
      KeyPrefix.global_bases counts emptyBases = ok (some total,bs) ∧
      Keys.join counts.val bs.val = ok (t.bases.val,t.words.val) ∧
      Directory ((workers d n ns r j).map Keys.Work.shard) d n r j total bs t ∧
      total.val = (spellings r j).dedup.length ∧
      WritesFrom (workers d n ns r j) (labelsFor (d.route n) r) select r j l out total bs t := by
  obtain ⟨fs,total,bs,t,sorted,masks,⟨rs,run,prefixes,joined⟩,dir,count,writes⟩ :=
    img.masked ready host data
  refine ⟨fs,rs,total,bs,t,sorted,masks,?_,prefixes,joined,dir,count,writes⟩
  rw [Keys.guardedRanges,run,bind_ok]
  exact (img.worker_checks ready host data run).2.1 fits

theorem GatheredImage.overflow (img : GatheredImage d n ns select r j l out)
    (ready : prepare r = .ok j) (host : Binding.InMemory r) (data : NameTable d n ns r j)
    (over : ¬FitsShards d r j) :
    Keys.guardedRanges (Keys.joinedBytes n (occurrenceLabels d n r j))
        (occurrenceLabels d n r j) ns = fail .panic := by
  obtain ⟨_,_,_,⟨_,run,_⟩,_⟩ := img.writes
  rw [Keys.guardedRanges,run,bind_ok]
  exact (img.worker_checks ready host data run).2.2 over

end LinkReference.Batch
