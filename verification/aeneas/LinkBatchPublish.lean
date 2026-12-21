import LinkBatchPackedWalk

/-! Replay the body that publishes a file-slot ID after local
numbering. It reads the occurrence, subtracts the file's first
global, obtains the local number and calls Rust's rebase. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve OccData
namespace LinkReference.Batch
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

def publishAt (r : Request) (file : Nat) (base : Std.U32) (t : Keys.Table)
    (slots : List (Option Std.U32)) (o : Occ) : Result (Std.Usize × Std.U32 × Std.U32) := do
  let i ← slotIndex r file o.sym
  let v ← loadLocal t base slots i.val o
  let id ← Keys.rebase v base
  ok (i,v,id)

def Returned (rs : List Keys.ShardCounts) (i : Nat) (src : Keys.Source) :=
  match src with
  | .keyed _ => True
  | .mapped e => ∃ c, rs[i]? = some c ∧ e ∈ c.2.2.rows

structure Published (d : NameData) (n : Std.Usize) (r : Request) (t : Keys.Table)
    (rs : List Keys.ShardCounts) (s : Keys.Shard) (base : Std.U32)
    (x : InputRow) (a : OccEntry) (id : Std.U32) : Prop where
  saved : saveKey d n x = ok (carried (d.route n x.spelling.bytes))
  returned : Returned rs a.shard (s.source (d.symbol n x.spelling.bytes))
  delivered : ∃ after i v,
    Assigned s (d.symbol n x.spelling.bytes) a.payload after ∧
    PhysicalSlot r x after.sym ∧
    (∃ word, Occ.impl.name after = ok (.Original (Keys.hostIndex x.spelling.bytes.length) word)) ∧
    publishAt r x.file base t (carries d n r x.file) after = ok (i,v,id) ∧
    i.val = x.index ∧ v.val = s.ordinal (d.symbol n x.spelling.bytes) ∧
    v.val < s.size ∧ id.val = base.val + v.val

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {fs : List PackedFile} {rs : List Keys.ShardCounts} {ss : List Keys.Shard}
    {x : InputRow} {a : OccEntry} {s : Keys.Shard} {t : Keys.Table} {base id : Std.U32}

theorem WorkersRead.returned (h : WorkersRead fs ss rs) {i : Nat} {nm : Keys.Name}
    (hit : ss[i]? = some s) (mem : s.Occurs nm) : Returned rs i (s.source nm) := by
  cases nm with
  | key => trivial
  | extra => exact h.entry hit mem

theorem Recorded.publish (row : Recorded d n r flags x a)
    (ready : prepare r = .ok j) (host : Binding.InMemory r) (data : d.Faithful n r j)
    (checked : LengthsChecked d flags r j) (mem : x ∈ activeRows r j)
    (read : WorkersRead fs ss rs) (hit : ss[bucketOf d x]? = some s)
    (installed : s.Installed base t) (occ : s.Occurs (d.symbol n x.spelling.bytes))
    (eq : id.val = base.val + s.ordinal (d.symbol n x.spelling.bytes)) :
    Published d n r t rs s base x a id := by
  obtain ⟨i,pos,idx,saved,slot⟩ := carried_slot ready host data mem row.physical
  have enc := (checked_iff ready host data flags).mp checked
  have small := encoded_length enc mem
  obtain ⟨after,v,assigned,sym,⟨word,original⟩,localId,ordinal⟩ :=
    assigned_local installed occ slot a.payload.sym small (d.confirm x.spelling.bytes)
  have length : UScalar.cast .Usize (Keys.narrow x.spelling.bytes.length) =
      Keys.hostIndex x.spelling.bytes.length := by
    have limit := enc x mem
    apply UScalar.eq_of_val_eq
    rw [Keys.wide,Keys.narrow_val (by omega),Keys.host_index (by scalar_tac)]
  have value : id.val = base.val + v.val := by rw [ordinal]; exact eq
  refine ⟨saved,?_,after,i,v,?_,?_,⟨word,?_⟩,?_,idx,ordinal,?_,value⟩
  · rw [row.shard]; exact read.returned hit occ
  · rw [row.form]; exact assigned
  · rw [sym]; exact row.physical
  · rwa [← length]
  · rw [publishAt,sym,pos,bind_ok,localId,bind_ok,Keys.rebased value.symm,bind_ok]
  · rw [ordinal]; exact Keys.Shard.bound occ

end LinkReference.Batch
