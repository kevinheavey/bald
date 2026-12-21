import LinkReadyNames

/-! The allocation and publications used by both writers also
supply a complete walk of the sixteen regions. No coverage or
initial value is assumed for the globals. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve LinkLayout
namespace LinkReference.Batch
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

def Initialized (d : NameData) (n : Std.Usize) (r : Request) (j : Job)
    (flags : InputRow → Std.U32) (fs : List PackedFile) (ss : List Keys.Shard)
    (bs : Keys.Bases) (t : Keys.Table) :=
  ss.length = 16 ∧ ∀ i < 16, ∃ s base vs a b, ss[i]? = some s ∧ bs.val[i]? = some base ∧
    ShardVisits d n r j flags fs ss i s base t vs ∧ BuiltNames r s vs a b

def InitializedImage (d : NameData) (n : Std.Usize) (ns : Keys.Widths)
    (flags : InputRow → Std.U32) (select : SelectorFn) (r : Request) (j : Job)
    (l : Layout) (out : ByteArray) :=
  let ws := workers d n ns r j
  ∃ fs, ∃ counts : Slice Keys.ShardCounts, ∃ total bs, ∃ t : Keys.Table,
    packedRanges (Keys.joinedBytes n (occurrenceLabels d n r j)) fs ns = ok counts.val ∧
    KeyPrefix.global_bases counts emptyBases = ok (some total,bs) ∧
    Keys.join counts.val bs.val = ok (t.bases.val,t.words.val) ∧
    Publications d n r j flags fs (ws.map Keys.Work.shard) counts.val total bs t ∧
    Initialized d n r j flags fs (ws.map Keys.Work.shard) bs t ∧
    total.val = (spellings r j).dedup.length ∧
    WritesFrom ws (labelsFor (d.route n) r) select r j l out total bs t

variable {d : NameData} {n : Std.Usize} {ns : Keys.Widths} {r : Request} {j : Job}
    {select : SelectorFn} {l : Layout} {out : ByteArray} {flags : InputRow → Std.U32}

theorem Publications.initialized {ss : List Keys.Shard} {total : Std.U32} {bs : Keys.Bases}
    {t : Keys.Table} {fs : List PackedFile} {rs : List Keys.ShardCounts}
    (pub : Publications d n r j flags fs ss rs total bs t)
    (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (checked : LengthsChecked d flags r j) (len : ss.length = 16) :
    Initialized d n r j flags fs ss bs t := by
  refine ⟨len,?_⟩
  intro i lt
  have hit := List.getElem?_eq_getElem (show i < ss.length by omega)
  obtain ⟨base,atB,_,_⟩ := pub.directory.alloc.loaded _ _ hit
  obtain ⟨vs,walk⟩ := pub.visits ready host checked lt hit atB
  obtain ⟨a,b,full⟩ := walk.build pub.directory hit atB
  exact ⟨_,base,vs,a,b,hit,atB,walk,full⟩

theorem GatheredImage.initialized (img : GatheredImage d n ns select r j l out)
    (ready : prepare r = .ok j) (host : Binding.InMemory r) (data : NameTable d n ns r j)
    (checked : LengthsChecked d flags r j) (fits : FitsShards d r j) :
    InitializedImage d n ns flags select r j l out := by
  obtain ⟨fs,counts,total,bs,t,run,bases,table,pub,count,writes⟩ :=
    img.published ready host data checked fits
  refine ⟨fs,counts,total,bs,t,run,bases,table,pub,pub.initialized ready host checked ?_,count,writes⟩
  rw [List.length_map,workers,Keys.plan,(Keys.dimensions ..).1,data.shards]

theorem link_initialized (mode : GlobalValue.Mode) (ok : link r = .ok out) (host : InCore r) :
    ∃ j, prepare r = .ok j ∧ ((catalog j).length ≤ 2^64 →
      ∀ d n ns flags, NameTable d n ns r j → LengthsChecked d flags r j → FitsShards d r j →
      InitializedImage d n ns flags (withMasks mode r (nativeDefinitions r)) r j (layout j) out) := by
  obtain ⟨j,ready,run⟩ := link_gathered mode ok host
  exact ⟨j,ready,fun bound d n ns _ data =>
    (run bound d n ns data).initialized ready host.inMemory data⟩

end LinkReference.Batch
