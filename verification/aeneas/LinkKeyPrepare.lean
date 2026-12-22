import LinkKeyShard

/-! Finish both local numberings before the global prefix sum. The
numbered bitmap is retained for the second pass, when the shard's
base becomes available. -/
open Aeneas Aeneas.Std Result KeyBitmap KeyNumbers.bald_resolve_names
namespace LinkReference.Keys
set_option maxHeartbeats 4000000

structure Work where
  shard : Shard
  bases : Bases
  words : Bits

structure Work.Valid (w : Work) : Prop where
  binary : ∀ g ∈ w.shard.groups.val, BinaryWord g
  bases : w.bases.val.length = w.shard.groups.val.length
  words : w.words.val.length = w.shard.groups.val.length
  fit : w.shard.size < 2^32

structure Draft where
  shard : Shard
  part : Table
  rows : List ShardEntry
  state : Extra.State

abbrev ShardCounts := Counts Draft

def prepare (w : Work) : Result ShardCounts := do
  let k ← number_keys w.shard.groups w.bases w.words 0#u32
  let e ← Extra.scan k.1 (0#u32,[]) w.shard.extras
  ok (k.1,e.2.1,⟨w.shard,⟨k.2.1,k.2.2⟩,e.1,e.2⟩)

def finish (d : Draft) (base : Std.U32) : Result Table := do
  let b ← rebase_keys d.part.bases base
  ok ⟨b,d.part.words⟩

structure Prepared (r : ShardCounts) : Prop where
  keys : r.1.val = r.2.2.shard.keys
  names : r.2.1.val = r.2.2.shard.names.length
  occurrences : r.2.2.rows = r.2.2.shard.extras.map (Extra.assigned r.1 r.2.2.shard.names)
  entries : r.2.2.state = Extra.table r.1 r.2.2.shard.names
  rebased : ∀ base : Std.U32, base.val + width r < 2^32 → ∃ part,
    finish r.2.2 base = ok part ∧ Built r.2.2.shard.groups base.val part

theorem Prepared.width_eq {r : ShardCounts} (h : Prepared r) : width r = r.2.2.shard.size := by
  rw [width,h.keys,h.names,Shard.size]

theorem prepare_ok {w : Work} (h : w.Valid) :
    ∃ r, prepare w = ok r ∧ r.2.2.shard = w.shard ∧ Prepared r := by
  have small := h.fit
  rw [Shard.size] at small
  have room : (0#u32).val + pop (cells w.shard.groups.val) < 2^32 := by
    change 0 + w.shard.keys < _
    omega
  obtain ⟨k,b,t,call,keys,_,_⟩ := numbered h.binary 0#u32 room w.bases w.words h.bases h.words
  have keq : k.val = w.shard.keys := by simpa [Shard.keys] using keys
  have scan := Extra.scan_ok k [] w.shard.extras (by
    change k.val + w.shard.names.length < _
    rw [keq]
    exact small)
  let d : Draft := ⟨w.shard,⟨b,t⟩,w.shard.extras.map (Extra.assigned k w.shard.names),
    Extra.table k w.shard.names⟩
  let r : ShardCounts := (k,narrow w.shard.names.length,d)
  have len : (narrow w.shard.names.length).val = w.shard.names.length := narrow_val (by omega)
  refine ⟨r,?_,rfl,keq,len,rfl,rfl,?_⟩
  · unfold prepare
    rw [call,bind_ok]
    change (do let e ← Extra.scan k (Extra.table k []) w.shard.extras
               ok (k,e.2.1,⟨w.shard,⟨b,t⟩,e.1,e.2⟩)) = ok r
    rw [scan,bind_ok]
    rfl
  · intro base fit
    change base.val + (k.val + (narrow w.shard.names.length).val) < 2^32 at fit
    have bound : base.val + (0#u32).val + pop (cells w.shard.groups.val) < 2^32 := by
      omega
    obtain ⟨count,part,run,_,built⟩ := built h.binary 0#u32 base bound w.bases w.words h.bases h.words
    refine ⟨part,?_,by simpa using built⟩
    rw [build,call,bind_ok] at run
    change (do let x ← rebase_keys b base
               ok (k,⟨x,t⟩)) = ok (count,part) at run
    change (do let x ← rebase_keys b base
               ok ⟨x,t⟩) = ok part
    cases e : rebase_keys b base <;> simp [e] at run ⊢
    exact run.2

end LinkReference.Keys
