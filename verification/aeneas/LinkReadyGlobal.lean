import LinkReadyJoin

/-! Read one name array by global ID, including slots that are
present only in selected zero-fill objects. The inverse property
also excludes holes or names from unselected files. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

def spellingOf (nameBytes : Binding.Bytes) := nameBytes.val.map UScalar.val

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {ss : List Keys.Shard} {total : Std.U32} {bs : Keys.Bases} {t : Keys.Table}
    {fs : List PackedFile} {ps : List NamePart}

namespace NameParts

theorem row (h : NameParts d n r j flags fs ss bs t ps)
    (dir : Directory ss d n r j total bs t) {x : InputRow} (mem : x ∈ activeRows r j) :
    let id := Keys.idFor ss (d.route n x.spelling.bytes)
    ∃ key, (joinedNames ps)[id.val]? = some key ∧ spellingOf key = x.spelling.bytes ∧
      Globals.bald_resolve_types.Global.impl.undefined key = ok (GlobalValue.initial key) := by
  have lt : bucketOf d x < ps.length := by rw [h.length]; exact Nat.mod_lt _ (by decide)
  have hit := List.getElem?_eq_getElem lt
  obtain ⟨walk,_⟩ := h.slot _ _ hit
  have contains : x ∈ Scatter.bucket (bucketOf d) (activeRows r j) (bucketOf d x) :=
    List.mem_filter.mpr ⟨mem,by simp⟩
  rw [← walk.rows] at contains
  obtain ⟨v,live,rfl⟩ := List.mem_map.mp contains
  have valid := walk.valid _ live
  have atS := congrArg (Option.map NamePart.shard) hit
  have atB := congrArg (Option.map NamePart.base) hit
  rw [← List.getElem?_map,h.shards,Option.map_some] at atS
  rw [← List.getElem?_map,h.bases,Option.map_some] at atB
  obtain ⟨base,stored,start,_⟩ := dir.alloc.loaded _ _ atS
  have eq := Option.some.inj (atB.symm.trans stored)
  intro id
  refine ⟨v.key,?_,valid.spelling,valid.construct⟩
  have result := joined_at hit valid.bound
  rw [h.shards,← start,← eq,← valid.id,walk.first dir live] at result
  exact result

theorem inverse (h : NameParts d n r j flags fs ss bs t ps)
    (dir : Directory ss d n r j total bs t) {id : Std.U32} (lt : id.val < total.val) :
    ∃ key x, x ∈ activeRows r j ∧
      (fileIds ss (d.route n) r x.file)[x.index]? = some id ∧
      (joinedNames ps)[id.val]? = some key ∧ spellingOf key = x.spelling.bytes ∧
      (Keys.sequence 0 ss)[id.val]? = some (d.route n (spellingOf key)) := by
  obtain ⟨x,mem,_,slot⟩ := dir.inverse lt
  obtain ⟨key,hit,bytes,_⟩ := h.row dir mem
  obtain ⟨stored,_,lookup,_⟩ := dir.row mem
  have same := Option.some.inj (stored.symm.trans slot)
  rw [same] at hit lookup
  exact ⟨key,x,mem,slot,hit,bytes,by rw [bytes]; exact lookup⟩

end NameParts
end LinkReference.Batch
