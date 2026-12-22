import LinkArchiveInsert
import LinkBatchStaged

/-! Fold each shard from the empty table, then collect the sixteen
results in order. The seed supplies only fields ignored by lookup. -/
open Aeneas Aeneas.Std Result ArchiveProbe
namespace LinkReference.Archive
set_option maxHeartbeats 3600000

def fill (home : Bucket) (t : Catalog) (i : Nat) :
    Filling → List Keys.Stamp → Result Filling
  | x, [] => ok x
  | x, q::qs => do
    let y ← Filling.step home t i x q
    fill home t i y qs

def shardFor (home : Bucket) (t : Catalog) (i : Nat) : Result Shard := do
  let x ← fill home t i ⟨emptyShard,0#usize⟩ (t.records i)
  ok x.table

def assemble (home : Bucket) (t : Catalog) (seed : LazyTable) : Result LazyTable := do
  let tables ← (List.range 16).mapM (shardFor home t)
  if h : tables.length ≤ Std.Usize.max then
    ok { seed with
      queries := none
      shard_mask := 15#usize
      shards := .from tables h
      bloom := bloom t.hashes
      key_ranges := some t.ranges }
  else fail .integerOverflow

variable {t : Catalog} {home : Bucket} {i : Nat}

theorem filled (fit : t.Fits) (lt : i < 16) (qs : List Keys.Stamp)
    {x : Filling} {ss : List Keys.Stamp} (track : x.Tracks home t i ss)
    (order : t.names i = Keys.Extra.order ss qs) :
    ∃ y, fill home t i x qs = ok y ∧ y.Tracks home t i (t.names i) := by
  induction qs generalizing x ss with
  | nil =>
    change t.names i = ss at order
    exact ⟨x,rfl,order.symm ▸ track⟩
  | cons q qs ih =>
    obtain ⟨y,done,next⟩ := track.next fit lt order
    obtain ⟨z,all,ok⟩ := ih next order
    exact ⟨z,by rw [fill,done,bind_ok,all],ok⟩

theorem shard_for (home : Bucket) (fit : t.Fits) (lt : i < 16) :
    ∃ x, shardFor home t i = ok x ∧ Distributed home x (t.stored i) := by
  have initial : Filling.Tracks home t i ⟨emptyShard,0#usize⟩ [] := ⟨rfl,vacant home⟩
  obtain ⟨y,done,tracks⟩ := filled fit lt (t.records i) initial rfl
  exact ⟨y.table,by rw [shardFor,done,bind_ok],tracks.placed⟩

theorem assembled (fit : t.Fits) (home : Bucket) (seed : LazyTable) :
    ∃ table, assemble home t seed = ok table ∧ t.Built table ∧ table.queries = none ∧
      table.shards.val.length = 16 ∧
      ∀ i, i < 16 → ∃ x, table.shards.val[i]? = some x ∧
        shardFor home t i = ok x ∧ Distributed home x (t.stored i) := by
  obtain ⟨xs,done,len,all⟩ := Batch.staged (shardFor home t) (List.range 16)
    (fun _ i x => Distributed home x (t.stored i))
    (fun _ i hit => shard_for home fit (List.mem_range.mp (List.mem_of_getElem? hit)))
  rw [List.length_range] at len
  have bound : xs.length ≤ Std.Usize.max := by rw [len]; scalar_tac
  let result := { seed with
    queries := none
    shard_mask := 15#usize
    shards := .from xs bound
    bloom := bloom t.hashes
    key_ranges := some t.ranges }
  have each (i : Nat) (lt : i < 16) := all i i (by simp [lt])
  have data : result.shards.val = xs := by simp [result]
  refine ⟨result,?_,⟨rfl,rfl,rfl,?_⟩,rfl,by rw [data,len],by rw [data]; exact each⟩
  · rw [assemble,done,bind_ok,dite_eq_left bound]
  · intro i lt
    obtain ⟨x,hit,_,dist⟩ := each i lt
    exact ⟨x,by rw [data,hit],dist.covers⟩

end LinkReference.Archive
