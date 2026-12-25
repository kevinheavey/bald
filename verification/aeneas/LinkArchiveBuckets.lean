import LinkArchiveQuery

/-! A concrete implementation of the candidate interface for a
fresh shard. A bucket can contain arbitrary hash collisions. Insertion
conses onto its chain. Order within a bucket is immaterial. -/
open Aeneas Aeneas.Std Result ArchiveProbe ArchiveProbe.bald_resolve_lazy_shard
namespace LinkReference.Archive
open hashbrown_1.table.HashTable
set_option maxHeartbeats 3000000

abbrev Bucket := Std.U64 → Std.Usize

def emptyShard : Shard := ⟨fun _ => []⟩

def insert (home : Bucket) (table : Shard) (e : LazyEntry) : Shard :=
  ⟨fun c =>
    if home e.confirm = home c then e :: table.candidates c else table.candidates c⟩

def Distributed (home : Bucket) (table : Shard) (xs : List LazyEntry) : Prop :=
  ∀ c, (table.candidates c).Perm (xs.filter (fun e => home e.confirm == home c))

variable {home : Bucket} {table : Shard} {xs : List LazyEntry}

theorem vacant (home : Bucket) : Distributed home emptyShard [] := by
  intro c; exact .nil

theorem Distributed.add (h : Distributed home table xs) (e : LazyEntry) :
    Distributed home (insert home table e) (xs ++ [e]) := by
  intro c
  by_cases eq : home e.confirm = home c
  · simp only [insert,eq,ite_true,List.filter_append,List.filter_cons,beq_self_eq_true,
      List.filter_nil]
    exact (List.Perm.cons e (h c)).trans (List.perm_append_comm (l₁ := [e]))
  · simpa [insert,eq] using h c

theorem Distributed.covers (h : Distributed home table xs) : Covers table xs where
  sound c _ mem := (List.mem_filter.mp ((h c).mem_iff.mp mem)).1
  complete e mem := (h e.confirm).mem_iff.mpr (List.mem_filter.mpr ⟨mem,beq_self_eq_true _⟩)

def find (table : Shard) (q : Keys.Stamp) :=
  search compareEntry
    (q.confirm,UScalar.cast .Usize q.length) (table.candidates q.confirm)

theorem found {t : Catalog} {i : Nat} {ss : List Keys.Stamp}
    (h : Covers table (ss.map (t.pack i))) (q : Keys.Stamp) :
    find table q = ok (if q ∈ ss then some (t.pack i q) else none) := by
  let r : Route := ⟨0#u64,q⟩
  have same (s : Keys.Stamp) : matchesName q.confirm (UScalar.cast .Usize q.length) (t.pack i s) ↔ s = q :=
    Catalog.compare t i s r
  rw [find,scan]
  cases hit : (table.candidates q.confirm).find? (matchesName q.confirm (UScalar.cast .Usize q.length)) with
  | none =>
    have miss : q ∉ ss := by
      intro mem
      have actual := h.complete (t.pack i q) (List.mem_map_of_mem mem)
      exact (List.find?_eq_none.mp hit _ actual) ((same q).mpr rfl)
    rw [ite_eq_right miss]
  | some e =>
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp (h.sound _ e (List.mem_of_find?_eq_some hit))
    have eq := (same s).mp (List.find?_some hit)
    subst s
    rw [ite_eq_left mem]

end LinkReference.Archive
