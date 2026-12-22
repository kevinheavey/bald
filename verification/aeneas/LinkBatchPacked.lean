import LinkBatchPackedRanges

/-! Both ELF writers can use the allocation built with the worker
inputs read from packed records. The same replay reaches the
translated guard on an oversized shard. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve LinkLayout
namespace LinkReference.Batch
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

variable {d : NameData} {n : Std.Usize} {ns : Keys.Widths} {r : Request} {j : Job}
    {select : SelectorFn} {l : Layout} {out : ByteArray} {flags : InputRow → Std.U32}

theorem GatheredImage.packed (img : GatheredImage d n ns select r j l out)
    (ready : prepare r = .ok j) (host : Binding.InMemory r) (data : NameTable d n ns r j)
    (checked : LengthsChecked d flags r j) (fits : FitsShards d r j) :
    ∃ fs, ∃ counts : Slice Keys.ShardCounts, ∃ total bs, ∃ t : Keys.Table,
      PackedFiles d n r j flags fs ∧
      packedRanges (Keys.joinedBytes n (occurrenceLabels d n r j)) fs ns = ok counts.val ∧
      KeyPrefix.global_bases counts emptyBases = ok (some total,bs) ∧
      Keys.join counts.val bs.val = ok (t.bases.val,t.words.val) ∧
      Directory ((workers d n ns r j).map Keys.Work.shard) d n r j total bs t ∧
      total.val = (spellings r j).dedup.length ∧
      WritesFrom (workers d n ns r j) (labelsFor (d.route n) r) select r j l out total bs t := by
  obtain ⟨fs,packed⟩ := packed_files ready host data.toFaithful checked
  obtain ⟨_,counts,total,bs,t,_,_,run,rest⟩ := img.guarded ready host data fits
  exact ⟨fs,counts,total,bs,t,packed,(packed.ranges _ data.shards).trans run,rest⟩

theorem GatheredImage.packed_overflow (img : GatheredImage d n ns select r j l out)
    (ready : prepare r = .ok j) (host : Binding.InMemory r) (data : NameTable d n ns r j)
    (checked : LengthsChecked d flags r j) (over : ¬FitsShards d r j) :
    ∃ fs, PackedFiles d n r j flags fs ∧
      packedRanges (Keys.joinedBytes n (occurrenceLabels d n r j)) fs ns = fail .panic := by
  obtain ⟨fs,packed⟩ := packed_files ready host data.toFaithful checked
  exact ⟨fs,packed,(packed.ranges _ data.shards).trans (img.overflow ready host data over)⟩

end LinkReference.Batch
