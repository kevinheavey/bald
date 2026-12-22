import LinkArchiveSingle

/-! Probe the single bucket directory using the original hash. Its
only shard starts at zero. No partition is exposed to numbering. -/
open Aeneas Aeneas.Std Result ArchiveProbe LinkResolve LinkObjects
namespace LinkReference.Archive
set_option maxHeartbeats 3600000

def direct (home : Bucket) (i : Input) (g : Hashes) (flags : Flags) (shell : LazyTable) :
    Result LazyTable := do
  let shard ← shardFor home (fromInput i g.single flags) 0
  ok { shell with
    queries := none
    shard_mask := 0#usize
    shards := .from [shard] (by simp; scalar_tac)
    bloom := bloom (fromInput i g flags).hashes
    key_ranges := none }

structure DirectTable (i : Input) (g : Hashes) (flags : Flags) (table : LazyTable) : Prop where
  mask : table.shard_mask = 0#usize
  ranges : table.key_ranges = none
  all : table.queries = none
  bits : table.bloom = bloom (fromInput i g flags).hashes
  entries : ∃ shard, table.shards.val = [shard] ∧
    Covers shard ((fromInput i g.single flags).stored 0)

variable {i : Input} {g : Hashes} {flags : Flags} {table : LazyTable}

theorem one (small : (providers i).length < 16384) (g : Hashes) (flags : Flags)
    (home : Bucket) (shell : LazyTable) :
    ∃ table, direct home i g flags shell = ok table ∧ DirectTable i g flags table := by
  obtain ⟨shard,run,dist⟩ := shard_for home (direct_fit small g flags) (i := 0) (by decide)
  rw [direct,run,bind_ok]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,shard,by simp,dist.covers⟩

theorem DirectTable.read (built : DirectTable i g flags table) (small : (providers i).length < 16384)
    (bs : List Nat) :
    let x := g.route bs
    LazyTable.Insts.Bald_resolve_namesKeyProbe.key table x.hash x.stamp.confirm x.len =
      ok ((fromInput i g.single flags).result (g.single.route bs)) := by
  intro x
  obtain ⟨shard,all,data⟩ := built.entries
  have zero : (index table.shard_mask x.hash).val = 0 := by
    rw [built.mask,index,UScalar.val_and]
    exact Nat.and_zero _
  have route := single_query g bs
  apply (direct_fit small g flags).read_at (g.single.route bs) x.hash route.2.symm
    (built.bits.trans (same_filter ..)) (shard := shard)
  · rw [zero,all]; rfl
  · rw [route.1]; exact data

theorem DirectTable.access (built : DirectTable i g flags table) (small : (providers i).length < 16384) :
    Access (fromInput i g.single flags) g.single table g (providers i).length where
  probe k := by
    rw [probeKey,Catalog.id]
    cases ext : LinkObjects.external k with
    | false => rfl
    | true => exact built.read small (bytesOfKey k)
  room hit := direct_slot (direct_fit small g flags) hit

end LinkReference.Archive
