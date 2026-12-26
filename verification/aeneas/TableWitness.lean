import ScanWitness
import TableBuilt
import TableLookup

/-! The name table of the link in `ScanWitness` is made as `Made` says, from one part. So the assumptions of `built_exact` do not
exclude each other. -/
open Aeneas Aeneas.Std Result
open bald_resolve_lazy_shard (Shard Definition LazyEntry)
open bald_resolve_lazy_shard.bald_resolve_lazy_providers (MemberIndex Metadata)
open NameRow (Key key)
open NameShard (Filled about named)
open TableBuilt
namespace ScanWitness
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def at_ (n : Std.U32) (h : n.val ≠ 0 := by decide) : MemberIndex := ⟨⟨n, by scalar_tac⟩⟩
def ordinal (n : Std.Usize) (h : n.val ≠ 0 := by scalar_tac) : bald_resolve_lazy_shard.bald_resolve_lazy_buffers.NameOrdinal := ⟨⟨n, by scalar_tac⟩⟩

def shelves : bald_resolve_lazy_shard.bald_resolve_scan_order.ScanOrder :=
  ⟨vec [4#u32, 4#u32, 4#u32], none, vec [], vec [0#u32, 1#u32, 1#u32], false, false, false, false⟩

def spell (k : Nat) : Key := if k = 1 then (1#u64, 1#u32) else if k = 2 then (2#u64, 1#u32) else (3#u64, 1#u32)

theorem spelled (k : Nat) : (spell k = (1#u64, 1#u32) ↔ k = 1) ∧ (spell k = (2#u64, 1#u32) ↔ k = 2) := by
  unfold spell
  by_cases h : k = 1
  · subst h; decide
  · by_cases g : k = 2
    · subst g; decide
    · simp only [h, g, ite_false, iff_false]; decide

/-- The first member defines name 2, and the second name 1. -/
def part : Part where
  shard := ⟨[⟨1#u64, ordinal 4#usize, 1#u32⟩, ⟨2#u64, ordinal 8#usize, 1#u32⟩], ⟨[]⟩, ⟨none, 0#usize⟩, vec [], 0#usize, 2#usize⟩
  slots := [some ⟨at_ 3#u32, some (at_ 3#u32)⟩, some ⟨at_ 2#u32, some (at_ 2#u32)⟩]
  defs := [⟨2#u64, 1#u32, at_ 2#u32, 1#usize, true⟩, ⟨1#u64, 1#u32, at_ 3#u32, 1#usize, true⟩]
  lists := []

/-- A name with one definition has no row and no flag. -/
theorem lone (n : Std.Usize) (z : n.val ≠ 0) (h : n = 4#usize ∨ n = 8#usize) (i : Nat) (md : Metadata) (any : NameProviders.number md.any_member = i) (real : md.real_member.map NameProviders.number = some i) :
    NameRow.Named shelves [(i, true)] (ordinal n z) md none where
  first := by simp [any]
  real := by simpa using real
  several := by
    have : ¬NameOrdinals.several (ordinal n z) := by unfold NameOrdinals.several ordinal; rcases h with rfl | rfl <;> decide +revert
    simp [this, NameHeads.rows, NameHeads.push]
  twice := by
    have : ¬NameOrdinals.twice (ordinal n z) := by unfold NameOrdinals.twice ordinal; rcases h with rfl | rfl <;> decide +revert
    simp [this, NameHeads.Twin]
  listed := by simp [NameHeads.rows, NameHeads.push]

theorem filled : Filled shelves part.defs part.shard part.slots where
  once := by decide
  used := rfl
  lists := by simp [part]
  few := by decide
  known k := by
    simp only [part, key, named, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨_, .inr rfl, rfl⟩
      · exact ⟨_, .inl rfl, rfl⟩
    · rintro ⟨d, rfl | rfl, rfl⟩
      · exact .inr rfl
      · exact .inl rfl
  bare k _ := by simp [NameShard.row, part]
  at_ n e h := by
    rcases n with - | - | n
    · cases h
      exact ⟨rfl, _, rfl, lone _ (by scalar_tac) (.inl rfl) 2 _ rfl rfl⟩
    · cases h
      exact ⟨rfl, _, rfl, lone _ (by scalar_tac) (.inr rfl) 1 _ rfl rfl⟩
    · simp [part] at h

def archive (i : Nat) : Option Str := if i = 0 then none else some spelt

theorem order_built : ScanSeat.Built order (fun _ => 4) archive where
  same := by decide
  ranks i h := by
    have : i = 0 ∨ i = 1 ∨ i = 2 := by have : i < 3 := h; omega
    rcases this with rfl | rfl | rfl <;> decide
  starts i h := by
    have joined : ScanStarts.Joined (fun _ => 4) archive 1 := ⟨⟨_, rfl, rfl⟩, rfl⟩
    have apart : ¬ScanStarts.Joined (fun _ => 4) archive 0 := by unfold ScanStarts.Joined archive; simp
    have : i = 0 ∨ i = 1 ∨ i = 2 := by have : i < 3 := h; omega
    rcases this with rfl | rfl | rfl
    · rfl
    · simp only [ScanStarts.startsOf, apart, ite_false]; rfl
    · simp only [ScanStarts.startsOf, joined, apart, ite_true, ite_false]; rfl

theorem made : Made archives shelves spell [part] where
  start := rfl
  filled p hp := by cases List.mem_singleton.mp hp; exact filled
  listing p hp := by
    cases List.mem_singleton.mp hp
    exact ⟨fun e _ v h => by simp [NameShard.row, part] at h, fun i h => by simp [part] at h, by simp [part]⟩
  sorted p hp := by cases List.mem_singleton.mp hp; simp [part]; decide
  begins i p h := by
    rcases i with - | i
    · cases h; rfl
    · simp at h
  slots := rfl
  providers p hp i hi := by cases List.mem_singleton.mp hp; simp [part] at hi
  inside p hp d hd := by
    cases List.mem_singleton.mp hp
    simp only [part, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide
  gives k := by
    refine ⟨part, by simp, fun i => ?_, fun e => ?_⟩
    · rw [ScanWitness.gives]
      simp only [part, named, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨_, .inl rfl, rfl, rfl⟩
        · exact ⟨_, .inr rfl, rfl, rfl⟩
      · rintro ⟨d, rfl | rfl, h, rfl⟩
        · exact .inl ⟨(spelled k).2.mp h.symm, rfl⟩
        · exact .inr ⟨(spelled k).1.mp h.symm, rfl⟩
    · simp only [part, key, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro h
        rcases entries h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨_, .inl rfl, rfl, rfl⟩
        · exact ⟨_, .inr rfl, rfl, rfl⟩
      · rintro ⟨x, rfl | rfl, h, rfl⟩
        · cases (spelled k).1.mp h.symm; rfl
        · cases (spelled k).2.mp h.symm; rfl

/-- What `built_exact` says of this table. -/
theorem made_built : DrainRun.Built archives (table 0#u8 0#u8) :=
  built_exact made order_built rfl rfl rfl (built 0#u8 0#u8).within (built 0#u8 0#u8).sub
#print axioms made_built

/-- The same table with its shard of names, and a filter that has every hash of zero. -/
def searched : bald_resolve_extract_pipeline.bald_resolve_lazy_table.LazyTable :=
  { table 0#u8 0#u8 with shards := vec [part.shard.names.map TableLookup.moved], bloom := vec [1#u64], shard_mask := 0#usize }

/-- The assumptions of `lookup_exact` hold together. -/
theorem looks : TableLookup.Looks archives searched spell (fun _ => 0#u64) [part] where
  shards := by simp [searched, vec]
  leads k := by
    obtain ⟨p, hp, -, entries⟩ := made.gives k
    cases List.mem_singleton.mp hp
    refine ⟨part, ?_, entries⟩
    have : ((UScalar.cast .Usize (0#u64) : Std.Usize) &&& searched.shard_mask).val = 0 := by rw [UScalar.val_and]; simp [searched]
    rw [this]; rfl
  lit k e _ := by
    unfold bald_resolve_extract_pipeline.bald_resolve_lazy_table.LazyTable.may_contain
    have small : (6#i32 : Std.I32).toNat < UScalarTy.Usize.numBits := by
      show 6 < System.Platform.numBits
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    have slot : bald_resolve_extract_pipeline.bald_resolve_lazy_table.LazyTable.bloom_slot (0#u64) = ok (0#usize, 1#u64) := by
      unfold bald_resolve_extract_pipeline.bald_resolve_lazy_table.LazyTable.bloom_slot
      refine (Straight.pass (x := 0#u64) (by first | exact (Straight.shr _ _ (by decide)).trans rfl | rfl) _).trans ?_
      refine (Straight.pass (x := 0#usize) (congrArg ok (UScalar.eq_of_val_eq (by simp))) _).trans ?_
      refine (Straight.pass (x := 0#usize) (by first | exact (Straight.shr _ _ ⟨by decide, small⟩).trans (congrArg ok (UScalar.eq_of_val_eq (by show (0#System.Platform.numBits >>> (_ : Nat) : BitVec _).toNat = 0; simp))) | exact congrArg ok (UScalar.eq_of_val_eq (by show (0#System.Platform.numBits >>> (_ : Nat) : BitVec _).toNat = 0; simp))) _).trans ?_
      refine (Straight.pass (x := 0#usize) (congrArg ok (UScalar.eq_of_val_eq (by simp))) _).trans ?_
      have zero : (UScalar.cast .U32 (0#usize) : Std.U32) = 0#u32 := UScalar.eq_of_val_eq (by simp)
      first
        | exact (Straight.pass (x := 1#u64) rfl _).trans rfl
        | exact (Straight.pass (x := 1#u64) (congrArg ok ((Straight.shlU64By _ _ (by rw [zero]; decide)).trans (UScalar.eq_of_val_eq (by rw [zero]; rfl)))) _).trans rfl
    refine (Straight.pass slot _).trans ?_
    refine (Straight.pass (x := 1#u64) (by rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize, searched, vec]) _).trans ?_
    exact (Straight.pass (x := 1#u64) rfl _).trans rfl
#print axioms looks
end ScanWitness
