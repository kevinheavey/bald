import LinkBatchPack
import LinkBatchGuarded

/-! The shard index is used only to choose a scatter position. All
data read back from that position come from the packed occurrence. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve OccData
namespace LinkReference.Batch
set_option maxHeartbeats 3300000

structure OccEntry where
  shard : Nat
  payload : Occ

def packEntry (d : NameData) (n : Std.Usize) (r : Request) (flags : InputRow → Std.U32)
    (x : InputRow) : Result OccEntry := do
  let row ← d.readRow x
  let payload ← makeOccurrence d n r flags x row
  ok ⟨row.shard,payload⟩

structure Recorded (d : NameData) (n : Std.Usize) (r : Request) (flags : InputRow → Std.U32)
    (x : InputRow) (a : OccEntry) : Prop where
  made : packEntry d n r flags x = ok a
  shard : a.shard = bucketOf d x
  physical : PhysicalSlot r x a.payload.sym
  form : a.payload = packedRow d n x a.payload.sym
  keyed : Occ.impl.keyed a.payload = ok (keyBit (d.route n x.spelling.bytes))
  read : readStamp a.payload = ok (unkeyedStamp (d.route n x.spelling.bytes))

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {x : InputRow} {xs : List InputRow} {ys : List OccEntry}

theorem record_row (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (data : d.Faithful n r j) (checked : LengthsChecked d flags r j)
    (mem : x ∈ activeRows r j) : ∃ a, Recorded d n r flags x a := by
  have enc := (checked_iff ready host data flags).mp checked
  obtain ⟨pos,address,slot⟩ := absolute_slot ready host mem
  have index := (scan_active ready host).2 x mem
  have legal := Keys.legal (scan_occurrences ready host data.fresh).2
    (d.route n x.spelling.bytes) (List.mem_map_of_mem mem)
  refine ⟨⟨bucketOf d x,packedRow d n x pos⟩,?_,rfl,slot,rfl,
    (unpack_row d n enc mem pos).2.1,stamp_row d n enc mem pos legal⟩
  rw [packEntry,d.read_row,bind_ok,make_row d n flags (data.fresh x mem) enc mem index address,bind_ok]
  rfl

def readEntries (ys : List OccEntry) : Result (List Keys.Stamp) := do
  let stamps ← ys.mapM fun y => readStamp y.payload
  ok (stamps.filterMap id)

theorem record_rows (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (data : d.Faithful n r j) (checked : LengthsChecked d flags r j)
    (sub : xs ⊆ activeRows r j) :
    ∃ ys, xs.mapM (packEntry d n r flags) = ok ys ∧ List.Forall₂ (Recorded d n r flags) xs ys := by
  induction xs with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons x xs ih =>
    obtain ⟨a,h⟩ := record_row ready host data checked (sub List.mem_cons_self)
    obtain ⟨ys,done,tail⟩ := ih (fun _ mem => sub (List.mem_cons_of_mem _ mem))
    refine ⟨a::ys,?_,.cons h tail⟩
    rw [List.mapM_cons,h.made,bind_tc_ok,done,bind_tc_ok]
    rfl

theorem recorded_bucket (rows : List.Forall₂ (Recorded d n r flags) xs ys) (i : Nat) :
    List.Forall₂ (Recorded d n r flags) (Scatter.bucket (bucketOf d) xs i)
      (Scatter.bucket OccEntry.shard ys i) := by
  unfold Scatter.bucket
  induction rows with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.filter_cons,List.filter_cons,h.shard]
    split
    · exact .cons h ih
    · exact ih

theorem recorded_read (rows : List.Forall₂ (Recorded d n r flags) xs ys) :
    readEntries ys = ok ((routesFor d n xs).filterMap unkeyedStamp) := by
  suffices (ys.mapM fun y => readStamp y.payload) = ok ((routesFor d n xs).map unkeyedStamp) by
    rw [readEntries,this,bind_ok,List.filterMap_map]
    rfl
  induction rows with
  | nil => rfl
  | cons h _ ih =>
    rw [List.mapM_cons,h.read,bind_tc_ok,ih,bind_tc_ok]
    rfl

end LinkReference.Batch
