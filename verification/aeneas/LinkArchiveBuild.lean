import LinkArchiveRanges

/-! Construct the name directory from routed definition records.
Only stamps, flags and allocation indices enter its entries. -/
open Aeneas Aeneas.Std Result ArchiveProbe ArchiveProbe.bald_resolve_lazy_shard ArchiveProbe.bald_resolve_lazy_buffers
namespace LinkReference.Archive.Catalog
set_option maxHeartbeats 3600000

def allocate (t : Catalog) (i : Nat) (s : Keys.Stamp) : Result NameOrdinal := do
  let ord ← NameOrdinal.impl.new (Keys.hostIndex (t.position i s))
  match ord with
  | some x => NameOrdinal.impl.with_flags x (t.multi i s) (t.dup i s)
  | none => fail .panic

def pack (t : Catalog) (i : Nat) (s : Keys.Stamp) : LazyEntry :=
  let ord := match (t.allocate i s).match with
    | .ok x => x
    | _ => ⟨⟨4#usize,by decide⟩⟩
  ⟨s.confirm,ord,s.length⟩

def stored (t : Catalog) (i : Nat) := (t.names i).map (t.pack i)

def ranges (t : Catalog) : Slice Std.Usize :=
  .from ((List.range 17).map fun i => Keys.hostIndex (t.start i)) (by simp; scalar_tac)

def hashes (t : Catalog) := t.routes.map Route.hash

def build (t : Catalog) (seed : LazyTable) : LazyTable :=
  { seed with
    shard_mask := 15#usize
    shards := .from ((List.range 16).map fun i => exactBuckets (t.stored i)) (by simp; scalar_tac)
    bloom := Archive.bloom t.hashes
    key_ranges := some t.ranges }

structure Built (t : Catalog) (table : LazyTable) : Prop where
  mask : table.shard_mask = 15#usize
  lengths : table.key_ranges = some t.ranges
  bits : table.bloom = Archive.bloom t.hashes
  stores : ∀ i, i < 16 → ∃ shard, table.shards.val[i]? = some shard ∧ Covers shard (t.stored i)

variable {t : Catalog} {i : Nat} {s : Keys.Stamp}

theorem built (t : Catalog) (seed : LazyTable) : t.Built (t.build seed) where
  mask := rfl
  lengths := rfl
  bits := rfl
  stores i lt := ⟨_,by simp [build,lt],covers (t.stored i)⟩

theorem Fits.allocated (fit : t.Fits) (lt : i < 16) (mem : s ∈ t.names i) :
    (∃ y, t.allocate i s = ok y ∧ (t.pack i s).ordinal = y) ∧
      (number (t.pack i s)).val = t.position i s + 1 := by
  have bound := (fit.inside lt mem).2.2
  have space := fit.packed
  have ix : (Keys.hostIndex (t.position i s)).val = t.position i s :=
    Keys.host_index (by omega)
  obtain ⟨x,y,k,new,flags,read,eq⟩ := create (Keys.hostIndex (t.position i s))
    (by rw [ix]; omega) (t.multi i s) (t.dup i s)
  have alloc : t.allocate i s = ok y := by simp [allocate,new,flags]
  have same : (t.pack i s).ordinal = y := by rw [pack,alloc]; rfl
  have val : Keys.saved (raw y) = k := by
    rw [key] at read
    simpa using read
  exact ⟨⟨y,alloc,same⟩,by rw [number,same,val,eq,ix]⟩

theorem Fits.range (fit : t.Fits) (le : i ≤ 16) :
    ∃ n, t.ranges.val[i]? = some n ∧ n.val = t.start i := by
  have all : t.start 16 = t.capacity := by
    unfold start capacity
    rw [Keys.boundary,List.take_of_length_le (by simp [widths])]
  have bound : t.start i ≤ t.capacity := by
    rw [← all]
    exact Nat.mul_le_mul_right _ (Keys.boundary_le _ le)
  have space := fit.packed
  exact ⟨Keys.hostIndex (t.start i),by simp [ranges,show i < 17 by omega],Keys.host_index (by omega)⟩

end LinkReference.Archive.Catalog
