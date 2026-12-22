import LinkBatchPublish

/-! A final publication has three independent views of the same
number: the ID stored through the packed record, the ID read from
the name index, and the one at the physical input's suffix slot. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

def Publication (d : NameData) (n : Std.Usize) (r : Request)
    (ss : List Keys.Shard) (rs : List Keys.ShardCounts)
    (total : Std.U32) (bs : Keys.Bases) (t : Keys.Table) (x : InputRow) (a : OccEntry) :=
  let q := d.route n x.spelling.bytes
  let id := Keys.idFor ss q
  (fileIds ss (d.route n) r x.file)[x.index]? = some id ∧ id.val < total.val ∧
    ∃ s base, ss[a.shard]? = some s ∧ bs.val[a.shard]? = some base ∧
      s.Occurs q.symbol ∧ Keys.lookup t ⟨base,s.source q.symbol⟩ = ok (some id) ∧
      Published d n r t rs s base x a id

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {fs : List PackedFile} {rs : List Keys.ShardCounts} {ss : List Keys.Shard}
    {x : InputRow} {a : OccEntry} {total : Std.U32} {bs : Keys.Bases} {t : Keys.Table}

theorem Directory.publication (dir : Directory ss d n r j total bs t)
    (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (checked : LengthsChecked d flags r j) (read : WorkersRead fs ss rs)
    (mem : x ∈ activeRows r j) (row : Recorded d n r flags x a) :
    Publication d n r ss rs total bs t x a := by
  let q := d.route n x.spelling.bytes
  obtain ⟨s,hit,occ⟩ := (dir.coverage q).mpr (List.mem_map_of_mem mem)
  obtain ⟨b,atB,start,installed⟩ := dir.alloc.loaded _ _ hit
  let o : Keys.Occurrence := ⟨b,s.source q.symbol⟩
  have route : Keys.Routed ss bs q o := ⟨s,hit,occ,atB,rfl⟩
  obtain ⟨_,bound,_,write,lookup⟩ := dir.alloc.direct dir.distinct route
  obtain ⟨u,v,atU,_,number,eq,_⟩ := dir.alloc.number route
  have same : v = Keys.idFor ss q := Result.ok_injective ((Keys.agreement number).1.symm.trans write)
  cases Option.some.inj (atU.symm.trans hit)
  rw [same,← start] at eq
  refine ⟨(dir.row mem).1,bound,_,b,?_,?_,occ,lookup,?_⟩
  · rw [row.shard]; exact hit
  · rw [row.shard]; exact atB
  · exact row.publish ready host dir.faith checked mem read hit installed occ eq

theorem Directory.published_row (dir : Directory ss d n r j total bs t)
    (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (checked : LengthsChecked d flags r j) (files : PackedFiles d n r j flags fs)
    (read : WorkersRead fs ss rs) (mem : x ∈ activeRows r j) :
    ∃ ys, readBucket fs (bucketOf d x) = ok ys ∧ ∃ a ∈ ys, Recorded d n r flags x a ∧
      Publication d n r ss rs total bs t x a := by
  obtain ⟨ys,call,a,hit,row⟩ := files.row mem
  exact ⟨ys,call,a,hit,row,dir.publication ready host checked read mem row⟩

theorem Directory.published_writer (dir : Directory ss d n r j total bs t)
    {xs : List Keys.Occurrence} {ids : List Std.U32} (mem : x ∈ activeRows r j)
    (rows : Routes ss bs (labelsFor (d.route n) r x.file) xs)
    (writes : xs.mapM (Keys.publish t) = ok ids) :
    ids[x.index]? = some (Keys.idFor ss (d.route n x.spelling.bytes)) := by
  rw [dir.writer rows writes]
  exact (dir.row mem).1

end LinkReference.Batch
