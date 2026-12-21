import LinkBatchRecords

/-! Scatter the actual records, then read the worker's comparisons
from initialized positions between the two translated offsets. A
masked-out file requires no range read. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 3400000

structure PackedFile where
  mask : Std.U16
  entries : Scatter.File OccEntry

def PackedFile.read (f : PackedFile) (i : Nat) : Result (List Keys.Stamp) := do
  let live ← Scatter.probe f.mask i
  if live then
    let rows ← f.entries.range i
    readEntries rows
  else ok []

def Packed (d : NameData) (n : Std.Usize) (r : Request) (flags : InputRow → Std.U32)
    (xs : List InputRow) (f : PackedFile) :=
  Masked d n xs f.mask ∧ ∃ ys, xs.mapM (packEntry d n r flags) = ok ys ∧
    List.Forall₂ (Recorded d n r flags) xs ys ∧ Scatter.Sorted OccEntry.shard ys f.entries

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {xs : List InputRow} {ys : List OccEntry} {f : PackedFile} {i : Nat}

private theorem bounded (rows : List.Forall₂ (Recorded d n r flags) xs ys) :
    ys.length = xs.length ∧ Scatter.Bounded OccEntry.shard ys := by
  induction rows with
  | nil => exact ⟨rfl,by simp [Scatter.Bounded]⟩
  | cons h _ ih =>
    refine ⟨congrArg Nat.succ ih.1,List.forall_mem_cons.mpr ⟨?_,ih.2⟩⟩
    rw [h.shard]
    exact Nat.mod_lt _ (by decide)

theorem pack_file (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (data : d.Faithful n r j) (checked : LengthsChecked d flags r j)
    (sub : xs ⊆ activeRows r j) (fit : xs.length < 2^32) :
    ∃ f, Packed d n r flags xs f := by
  obtain ⟨m,mask⟩ := make_mask (fun _ mem => (scan_active ready host).2 _ (sub mem))
    (fun _ mem => data.fresh _ (sub mem))
  obtain ⟨ys,done,rows⟩ := record_rows ready host data checked sub
  obtain ⟨len,small⟩ := bounded rows
  obtain ⟨file,sorted⟩ := Scatter.sorted (len.trans_lt fit) small
  exact ⟨⟨m,file⟩,mask,ys,done,rows,sorted⟩

theorem Packed.file (h : Packed d n r flags xs f) (lt : i < 16) :
    f.read i = ok (Keys.extrasAt (routesFor d n xs) i) := by
  obtain ⟨mask,ys,_,rows,sorted⟩ := h
  have read := recorded_read (recorded_bucket rows i)
  have labels : routesFor d n (Scatter.bucket (bucketOf d) xs i) =
      Scatter.bucket Keys.Label.shard (routesFor d n xs) i := by
    rw [routesFor,routesFor,Scatter.bucket,Scatter.bucket,List.filter_map]
    rfl
  rw [labels,extras_of_bucket] at read
  rw [PackedFile.read,mask.bits.2 i lt,bind_ok,sorted.range lt,bind_ok,read]
  cases Keys.extrasAt (routesFor d n xs) i <;> rfl

end LinkReference.Batch
