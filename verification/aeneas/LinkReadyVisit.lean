import LinkReadySource

/-! Keep each packed entry with the result of assigning its number.
The visit index is obtained from publishAt. On the initialization
path only the file and the post-assignment record supply the name. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve OccData
namespace LinkReference.Batch
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

structure GlobalVisit where
  row : InputRow
  entry : OccEntry
  after : Occ
  number : Std.U32
  key : Binding.Bytes

def readVisit (r : Request) (v : GlobalVisit) := initialName r v.row.file v.after

structure ValidVisit (d : NameData) (n : Std.Usize) (r : Request) (j : Job)
    (flags : InputRow → Std.U32) (ss : List Keys.Shard) (s : Keys.Shard)
    (base : Std.U32) (t : Keys.Table) (v : GlobalVisit) : Prop where
  active : v.row ∈ activeRows r j
  record : Recorded d n r flags v.row v.entry
  assigned : Assigned s (d.symbol n v.row.spelling.bytes) v.entry.payload v.after
  physical : PhysicalSlot r v.row v.after.sym
  publish : ∃ i : Std.Usize, i.val = v.row.index ∧
    publishAt r v.row.file base t (carries d n r v.row.file) v.after =
      ok (i,v.number,Keys.idFor ss (d.route n v.row.spelling.bytes))
  bound : v.number.val < s.size
  id : (Keys.idFor ss (d.route n v.row.spelling.bytes)).val = base.val + v.number.val
  spelling : v.key.val.map UScalar.val = v.row.spelling.bytes
  borrow : originalName r v.row.file v.after = ok v.key
  construct : Globals.bald_resolve_types.Global.impl.undefined v.key = ok (GlobalValue.initial v.key)
  read : readVisit r v = ok v.key

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {ss : List Keys.Shard} {total : Std.U32} {bs : Keys.Bases} {t : Keys.Table}
    {i : Nat} {s : Keys.Shard} {base : Std.U32} {fs : List PackedFile} {rs : List Keys.ShardCounts}

theorem Directory.visit (dir : Directory ss d n r j total bs t)
    (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (checked : LengthsChecked d flags r j) (read : WorkersRead fs ss rs)
    (hit : ss[i]? = some s) (atB : bs.val[i]? = some base)
    {x : InputRow} {a : OccEntry} (mem : x ∈ Scatter.bucket (bucketOf d) (activeRows r j) i)
    (row : Recorded d n r flags x a) :
    ∃ v, v.row = x ∧ v.entry = a ∧ ValidVisit d n r j flags ss s base t v := by
  obtain ⟨live,whereAt⟩ := List.mem_filter.mp mem
  have atI := row.shard.trans (beq_iff_eq.mp whereAt)
  obtain ⟨_,_,u,b,atS,atBase,_,_,p⟩ := dir.publication ready host checked read live row
  rw [atI] at atS atBase
  cases Option.some.inj (atS.symm.trans hit)
  cases Option.some.inj (atBase.symm.trans atB)
  obtain ⟨after,index,value,assigned,physical,tag,publish,idx,_,bound,id⟩ := p.delivered
  obtain ⟨key,borrow,spelling,construct,call⟩ :=
    initial_name host live (dir.faith.fresh _ live).1 physical tag
  refine ⟨⟨x,a,after,value,key⟩,rfl,rfl,live,row,assigned,physical,⟨index,idx,publish⟩,
    bound,id,spelling,borrow,construct,call⟩

end LinkReference.Batch
