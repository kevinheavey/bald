import LinkBatchPublication

/-! The file IDs used by both ELF writers are published by the
packed occurrences in the full resolution walk. The same table
and bases serve lookup, file slots and writing. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve LinkLayout
namespace LinkReference.Batch
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

structure Publications (d : NameData) (n : Std.Usize) (r : Request) (j : Job)
    (flags : InputRow → Std.U32) (fs : List PackedFile) (ss : List Keys.Shard)
    (rs : List Keys.ShardCounts) (total : Std.U32) (bs : Keys.Bases) (t : Keys.Table) : Prop where
  files : PackedFiles d n r j flags fs
  read : WorkersRead fs ss rs
  directory : Directory ss d n r j total bs t
  row : ∀ x ∈ activeRows r j, ∃ ys, readBucket fs (bucketOf d x) = ok ys ∧
    ∃ a ∈ ys, Recorded d n r flags x a ∧ Publication d n r ss rs total bs t x a
  writer : ∀ x ∈ activeRows r j, ∀ xs ids, Routes ss bs (labelsFor (d.route n) r x.file) xs →
    xs.mapM (Keys.publish t) = ok ids → ids[x.index]? = some (Keys.idFor ss (d.route n x.spelling.bytes))

def PublishedImage (d : NameData) (n : Std.Usize) (ns : Keys.Widths)
    (flags : InputRow → Std.U32) (select : SelectorFn) (r : Request) (j : Job)
    (l : Layout) (out : ByteArray) :=
  let ws := workers d n ns r j
  ∃ fs, ∃ counts : Slice Keys.ShardCounts, ∃ total bs, ∃ t : Keys.Table,
    packedRanges (Keys.joinedBytes n (occurrenceLabels d n r j)) fs ns = ok counts.val ∧
    KeyPrefix.global_bases counts emptyBases = ok (some total,bs) ∧
    Keys.join counts.val bs.val = ok (t.bases.val,t.words.val) ∧
    Publications d n r j flags fs (ws.map Keys.Work.shard) counts.val total bs t ∧
    total.val = (spellings r j).dedup.length ∧
    WritesFrom ws (labelsFor (d.route n) r) select r j l out total bs t

variable {d : NameData} {n : Std.Usize} {ns : Keys.Widths} {r : Request} {j : Job}
    {select : SelectorFn} {l : Layout} {out : ByteArray} {flags : InputRow → Std.U32}

theorem GatheredImage.published (img : GatheredImage d n ns select r j l out)
    (ready : prepare r = .ok j) (host : Binding.InMemory r) (data : NameTable d n ns r j)
    (checked : LengthsChecked d flags r j) (fits : FitsShards d r j) :
    PublishedImage d n ns flags select r j l out := by
  obtain ⟨fs,counts,total,bs,t,files,run,bases,table,dir,count,writes⟩ :=
    img.packed ready host data checked fits
  have read := img.packed_workers ready host data fits files run
  exact ⟨fs,counts,total,bs,t,run,bases,table,⟨files,read,dir,
    fun _ mem => dir.published_row ready host checked files read mem,
    fun _ mem _ _ => dir.published_writer mem⟩,count,writes⟩

theorem link_published (mode : GlobalValue.Mode) (ok : link r = .ok out) (host : InCore r) :
    ∃ j, prepare r = .ok j ∧ ((catalog j).length ≤ 2^64 →
      ∀ d n ns flags, NameTable d n ns r j → LengthsChecked d flags r j → FitsShards d r j →
      PublishedImage d n ns flags (withMasks mode r (nativeDefinitions r)) r j (layout j) out) := by
  obtain ⟨j,ready,run⟩ := link_gathered mode ok host
  exact ⟨j,ready,fun bound d n ns _ data =>
    (run bound d n ns data).published ready host.inMemory data⟩

end LinkReference.Batch
