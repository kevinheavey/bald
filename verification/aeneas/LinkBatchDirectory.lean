import LinkKeyDirectory
import LinkBatchGathered

/-! The directory covers all selected files, including unused symbols
and objects that supply only zero-fill storage. Each global ID comes
from a physical file slot, and two slots share an ID exactly when
the spellings read there are equal. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve LinkLayout
namespace LinkReference.Batch
set_option maxHeartbeats 3200000

def fileIds (ss : List Keys.Shard) (route : Router) (r : Request) (file : Nat) :=
  (labelsFor route r file).map (Keys.idFor ss)

structure Directory (ss : List Keys.Shard) (d : NameData) (n : Std.Usize)
    (r : Request) (j : Job) (total : Std.U32) (bs : Keys.Bases) (t : Keys.Table) : Prop where
  alloc : Keys.Allocated ss total bs t
  contents : (Keys.sequence 0 ss).Perm (occurrenceLabels d n r j).dedup
  coverage : ∀ q, Keys.Admits ss q ↔ q ∈ occurrenceLabels d n r j
  faith : d.Faithful n r j

variable {ss : List Keys.Shard} {d : NameData} {n : Std.Usize} {ns : Keys.Widths}
    {r : Request} {j : Job} {total : Std.U32} {bs : Keys.Bases} {t : Keys.Table}

theorem active_slot {a : InputRow} (mem : a ∈ activeRows r j) :
    (inputNames r a.file)[a.index]? = some a.spelling := by
  obtain ⟨o,_,rows⟩ := List.mem_flatMap.mp mem
  unfold rowsOf at rows
  split at rows
  · contradiction
  obtain ⟨⟨x,i⟩,m,rfl⟩ := List.mem_map.mp rows
  exact List.mk_mem_zipIdx_iff_getElem?.mp m

namespace Directory

theorem distinct (dir : Directory ss d n r j total bs t) : (Keys.sequence 0 ss).Nodup :=
  dir.contents.symm.nodup (List.nodup_dedup _)

theorem file (dir : Directory ss d n r j total bs t) {o : Object} {i : Nat}
    (mem : o ∈ select j.source.input) (slot : o.fileSlot = some i) :
    ∃ xs, List.Forall₂ (Keys.Routed ss bs) (labelsFor (d.route n) r i) xs ∧
      xs.mapM (Keys.publish t) = ok (fileIds ss (d.route n) r i) ∧
      xs.mapM (Keys.lookup t) = ok ((fileIds ss (d.route n) r i).map some) := by
  apply dir.alloc.file dir.distinct
  intro q hit
  obtain ⟨x,live,rfl⟩ := List.mem_map.mp hit
  obtain ⟨k,row⟩ := List.mem_iff_getElem?.mp live
  apply (dir.coverage _).mpr
  have used : (⟨i,k,x⟩ : InputRow) ∈ activeRows r j := by
    refine List.mem_flatMap.mpr ⟨o,mem,?_⟩
    rw [rowsOf,slot]
    exact indexed_row.mpr row
  exact List.mem_map_of_mem used

theorem row (dir : Directory ss d n r j total bs t) {a : InputRow} (mem : a ∈ activeRows r j) :
    let q := d.route n a.spelling.bytes
    let i := Keys.idFor ss q
    (fileIds ss (d.route n) r a.file)[a.index]? = some i ∧ i.val < total.val ∧
      (Keys.sequence 0 ss)[i.val]? = some q ∧
      ∃ x, Keys.Routed ss bs q x ∧ Keys.publish t x = ok i ∧ Keys.lookup t x = ok (some i) := by
  intro q i
  obtain ⟨x,route⟩ := dir.alloc.route ((dir.coverage q).mpr (List.mem_map_of_mem mem))
  obtain ⟨_,bound,hit,write,read⟩ := dir.alloc.direct dir.distinct route
  refine ⟨?_,bound,hit,x,route,write,read⟩
  rw [fileIds,labelsFor,List.getElem?_map,List.getElem?_map,active_slot mem]
  rfl

theorem alias_iff (dir : Directory ss d n r j total bs t) {a b : InputRow}
    (ha : a ∈ activeRows r j) (hb : b ∈ activeRows r j) :
    (fileIds ss (d.route n) r a.file)[a.index]? = (fileIds ss (d.route n) r b.file)[b.index]? ↔
      a.spelling.bytes = b.spelling.bytes := by
  obtain ⟨ia,_,qa,_⟩ := dir.row ha
  obtain ⟨ib,_,qb,_⟩ := dir.row hb
  rw [ia,ib,Option.some.injEq]
  constructor
  · intro eq
    rw [eq] at qa
    exact dir.faith.separates (List.mem_map_of_mem ha) (List.mem_map_of_mem hb)
      (Option.some.inj (qa.symm.trans qb))
  · intro eq
    rw [eq]

theorem inverse (dir : Directory ss d n r j total bs t) {id : Std.U32} (lt : id.val < total.val) :
    ∃ a ∈ activeRows r j, (inputNames r a.file)[a.index]? = some a.spelling ∧
      (fileIds ss (d.route n) r a.file)[a.index]? = some id := by
  rw [dir.alloc.count,← Keys.sequence_length 0] at lt
  have hit := List.getElem?_eq_getElem lt
  have q := List.mem_dedup.mp (dir.contents.mem_iff.mp (List.mem_of_getElem? hit))
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp q
  rw [← eq] at hit
  exact ⟨a,ha,active_slot ha,(dir.row ha).1.trans (congrArg some (Keys.idFor_at dir.distinct hit))⟩

end Directory
end LinkReference.Batch
