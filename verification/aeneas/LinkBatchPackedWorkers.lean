import LinkBatchLocal

/-! Relate the entries assigned to the packed records to the actual
ordered list returned by each worker. A repeat reuses the same
entry as its first occurrence in that shard. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve LinkLayout
namespace LinkReference.Batch
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

def WorkersRead (fs : List PackedFile) (ss : List Keys.Shard) (rs : List Keys.ShardCounts) :=
  ∀ i s, ss[i]? = some s → ∃ c, rs[i]? = some c ∧ Keys.Prepared c ∧
    c.2.2.shard = s ∧ readPacked i fs = ok s.extras ∧
    c.2.2.rows = s.extras.map (Keys.Extra.assigned (Keys.narrow s.keys) s.names)

variable {d : NameData} {n : Std.Usize} {ns : Keys.Widths} {r : Request} {j : Job}
    {select : SelectorFn} {l : Layout} {out : ByteArray} {flags : InputRow → Std.U32}
    {fs : List PackedFile} {rs : List Keys.ShardCounts}

private theorem packed_extras (data : NameTable d n ns r j) (files : PackedFiles d n r j flags fs)
    {i : Nat} {s : Keys.Shard} (hit : ((workers d n ns r j).map Keys.Work.shard)[i]? = some s) :
    readPacked i fs = ok s.extras := by
  rw [List.getElem?_map,workers,Keys.plan_at] at hit
  obtain ⟨m,atM,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨_,pos,rfl⟩ := Option.map_eq_some_iff.mp atM
  have lt := (List.getElem?_eq_some_iff.mp pos).1
  rw [data.shards] at lt
  exact files.read lt

theorem GatheredImage.packed_workers (img : GatheredImage d n ns select r j l out)
    (ready : prepare r = .ok j) (host : Binding.InMemory r) (data : NameTable d n ns r j)
    (fits : FitsShards d r j) (files : PackedFiles d n r j flags fs)
    (run : packedRanges (Keys.joinedBytes n (occurrenceLabels d n r j)) fs ns = ok rs) :
    WorkersRead fs ((workers d n ns r j).map Keys.Work.shard) rs := by
  have len : (Keys.joinedBytes n (occurrenceLabels d n r j)).val.length = Keys.extent ns*64 := by
    simp [Keys.joinedBytes,Keys.barrier,data.aligned]
  obtain ⟨cs,call,same,valid⟩ := Keys.all_prepared (data.partition ready host).valid
  have prepareAll : Keys.prepareAll (Keys.joinedBytes n (occurrenceLabels d n r j))
      (occurrenceLabels d n r j) ns = ok cs := by rw [Keys.prepare_all len]; exact call
  have guards := (img.worker_checks ready host data prepareAll).2.1 fits
  rw [files.ranges _ data.shards,Keys.guardedRanges,prepareAll,bind_ok,guards] at run
  cases Result.ok_injective run
  intro i s hit
  have read := packed_extras data files hit
  rw [← same,List.getElem?_map] at hit
  obtain ⟨c,atC,rfl⟩ := Option.map_eq_some_iff.mp hit
  have ok := valid c (List.mem_of_getElem? atC)
  have eq : Keys.narrow c.2.2.shard.keys = c.1 := by
    rw [← ok.keys]
    exact UScalar.eq_of_val_eq (Keys.narrow_val c.1.bv.isLt)
  refine ⟨c,atC,ok,rfl,read,?_⟩
  rw [Keys.owning,eq]
  exact ok.occurrences

theorem WorkersRead.entry {ss : List Keys.Shard} {i : Nat} {s : Keys.Shard} {q : Keys.Stamp}
    (h : WorkersRead fs ss rs) (hit : ss[i]? = some s) (mem : q ∈ s.extras) :
    ∃ c, rs[i]? = some c ∧ Keys.Extra.assigned (Keys.narrow s.keys) s.names q ∈ c.2.2.rows := by
  obtain ⟨c,atC,_,_,_,eq⟩ := h i s hit
  exact ⟨c,atC,by rw [eq]; exact List.mem_map_of_mem mem⟩

end LinkReference.Batch
