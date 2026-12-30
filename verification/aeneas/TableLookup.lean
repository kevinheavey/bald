import TableBuilt

/-! `LazyTable::entry` finds the entry of a name in the table that Bald made, if the hash of the name leads to its shard and its bit is
in the filter. -/
open Aeneas Aeneas.Std Result
open bald_resolve_extract_pipeline.bald_resolve_lazy_table (LazyTable EntryRef)
open NameRow (Key key)
open NameShard (named)
open DrainRun (Archives Gives)
open TableBuilt
namespace TableLookup

abbrev Old := bald_resolve_lazy_shard.LazyEntry
abbrev Entry := bald_resolve_extract_pipeline.bald_resolve_lazy_shard.LazyEntry
variable {σ : Type} [bald_resolve_extract_pipeline.Foreign σ] [bald_resolve_extract_pipeline.Calls σ]

/-- An entry of a shard, as the table has it. -/
def moved (x : Old) : Entry := ⟨x.confirm, x.ordinal, x.name_len⟩

/-- The table `t` has the shards that `parts` made. The hash of a name leads to the part with its definitions, and the filter has the hashes
of all names of the archives. -/
structure Looks (a : Archives) (t : LazyTable) (spell : Nat → Key) (hash : Nat → Std.U64) (parts : List Part) : Prop where
  shards : t.shards.val = parts.map fun p => p.shard.names.map moved
  leads : ∀ k, ∃ p, parts[((UScalar.cast .Usize (hash k) : Std.Usize) &&& t.shard_mask).val]? = some p ∧
    ∀ e, a.entry k = some e ↔ ∃ x ∈ p.shard.names, key x = spell k ∧ e = ⟨x.ordinal, ()⟩
  lit : ∀ k e, a.entry k = some e → LazyTable.may_contain t (hash k) = ok true

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

theorem matches_exact (x : Old) (c : Std.U64) (n : Std.Usize) (l : Std.U32) (h : n.val = l.val) :
    bald_resolve_extract_pipeline.bald_resolve_lazy_shard.LazyEntry.matches (moved x) c n = ok (decide (key x = (c, l))) := by
  have wide : ((UScalar.cast .Usize x.name_len : Std.Usize) = n) ↔ x.name_len = l := by
    rw [UScalar.eq_equiv, UScalar.eq_equiv, Std.U32.cast_Usize_val_eq, h]
  unfold bald_resolve_extract_pipeline.bald_resolve_lazy_shard.LazyEntry.matches bald_resolve_extract_pipeline.bald_resolve_types.same_name
  simp only [lift, bind_ok, moved, key, Prod.mk.injEq]
  by_cases c1 : x.confirm = c
  · refine (ite_eq_left c1).trans ?_
    exact congrArg ok (decide_eq_decide.mpr (wide.trans ⟨fun h => ⟨c1, h⟩, And.right⟩))
  · refine (ite_eq_right c1).trans ?_
    exact congrArg ok (decide_eq_false fun h => c1 h.1).symm

theorem find_exact (c : Std.U64) (n : Std.Usize) (l : Std.U32) (h : n.val = l.val) : ∀ xs : List Old,
    bald_resolve_extract_pipeline.hashbrown_1.table.HashTable.find.find
      bald_resolve_extract_pipeline.bald_resolve_lazy_table.LazyTable.probe.closure.Insts.CoreOpsFunctionFnMutTupleShared3LazyEntryBool (xs.map moved) (c, n) =
      ok ((xs.find? fun x => decide (key x = (c, l))).map moved)
  | [] => rfl
  | x :: xs => by
    refine (bald_resolve_extract_pipeline.hashbrown_1.table.HashTable.find.find.eq_def _ _ _).trans ?_
    dsimp only [List.map_cons]
    refine (Straight.pass (x := (decide (key x = (c, l)), (c, n))) ((Straight.pass (matches_exact x c n l h) _).trans rfl) _).trans ?_
    by_cases hit : key x = (c, l)
    · rw [List.find?_cons_of_pos (by simpa using hit), decide_eq_true hit]; rfl
    · rw [List.find?_cons_of_neg (by simpa using hit), decide_eq_false hit]; exact find_exact c n l h xs

/-- **`LazyTable::entry` finds the entry of a name**, or none if no archive has it. -/
theorem lookup_exact {a : Archives} {t : LazyTable} {spell : Nat → Key} {hash : Nat → Std.U64} {parts : List Part} (looks : Looks a t spell hash parts)
    (k : Nat) {n : Std.Usize} (len : n.val = (spell k).2.val) {r} (run : LazyTable.entry t (hash k) (spell k).1 n = ok r) : r = a.entry k := by
  unfold LazyTable.entry at run
  obtain ⟨b, maybe, run⟩ := PartialLoop.bound run
  cases b with
  | false =>
    cases ok_inj run
    cases e : a.entry k with
    | none => rfl
    | some e' => cases ok_inj (maybe.symm.trans (looks.lit k e' e))
  | true =>
    obtain ⟨p, at_, entries⟩ := looks.leads k
    obtain ⟨found, probe, run⟩ := PartialLoop.bound run
    have hp : p ∈ parts := List.mem_of_getElem? at_
    have shard : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) t.shards ((UScalar.cast .Usize (hash k) : Std.Usize) &&& t.shard_mask) = ok (p.shard.names.map moved) := by
      rw [alloc.vec.Vec.index_slice_index]
      have : t.shards.val[((UScalar.cast .Usize (hash k) : Std.Usize) &&& t.shard_mask).val]? = some (p.shard.names.map moved) := by rw [looks.shards, List.getElem?_map, at_]; rfl
      unfold alloc.vec.Vec.index_usize
      rw [show t.shards[((UScalar.cast .Usize (hash k) : Std.Usize) &&& t.shard_mask).val]? = _ from this]
    unfold LazyTable.probe at probe
    have probe := (Straight.pass (x := (UScalar.cast .Usize (hash k) : Std.Usize)) rfl _).symm.trans probe
    have probe := (Straight.pass (x := (UScalar.cast .Usize (hash k) : Std.Usize) &&& t.shard_mask) rfl _).symm.trans probe
    have probe := (Straight.pass shard _).symm.trans probe
    have probe := (find_exact (spell k).1 n (spell k).2 len p.shard.names).symm.trans probe
    cases ok_inj probe
    cases hit : p.shard.names.find? fun x => decide (key x = ((spell k).1, (spell k).2)) with
    | none =>
      rw [hit] at run
      cases ok_inj run
      cases e : a.entry k with
      | none => rfl
      | some e' =>
        obtain ⟨x, hx, ex, _⟩ := (entries e').mp e
        have := List.find?_eq_none.mp hit x hx
        simp [ex] at this
    | some x =>
      rw [hit] at run
      obtain ⟨y, made_, run⟩ := PartialLoop.bound (show (do let y ← EntryRef.new (moved x); ok (some y)) = ok r from run)
      cases ok_inj (show ok (⟨x.ordinal, ()⟩ : EntryRef) = ok y from made_)
      cases ok_inj run
      exact ((entries _).mpr ⟨x, List.mem_of_find?_eq_some hit, by simpa using List.find?_some hit, rfl⟩).symm
-- The two builds need different tactics.
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The hash zero has the first bit of the filter. -/
theorem first_slot : bald_resolve_extract_pipeline.bald_resolve_lazy_table.LazyTable.bloom_slot (0#u64) = ok (0#usize, 1#u64) := by
  have small : (6#i32 : Std.I32).toNat < UScalarTy.Usize.numBits := by
    show 6 < System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  unfold bald_resolve_extract_pipeline.bald_resolve_lazy_table.LazyTable.bloom_slot
  refine (Straight.pass (x := 0#u64) (by first | exact (Straight.shr _ _ (by decide)).trans rfl | rfl) _).trans ?_
  refine (Straight.pass (x := 0#usize) (congrArg ok (UScalar.eq_of_val_eq (by simp))) _).trans ?_
  refine (Straight.pass (x := 0#usize) (by first | exact (Straight.shr _ _ ⟨by decide, small⟩).trans (congrArg ok (UScalar.eq_of_val_eq (by show (0#System.Platform.numBits >>> (_ : Nat) : BitVec _).toNat = 0; simp))) | exact congrArg ok (UScalar.eq_of_val_eq (by show (0#System.Platform.numBits >>> (_ : Nat) : BitVec _).toNat = 0; simp))) _).trans ?_
  refine (Straight.pass (x := 0#usize) (congrArg ok (UScalar.eq_of_val_eq (by simp))) _).trans ?_
  have zero : (UScalar.cast .U32 (0#usize) : Std.U32) = 0#u32 := UScalar.eq_of_val_eq (by simp)
  first
    | exact (Straight.pass (x := 1#u64) rfl _).trans rfl
    | exact (Straight.pass (x := 1#u64) (congrArg ok ((Straight.shlU64By _ _ (by rw [zero]; decide)).trans (UScalar.eq_of_val_eq (by rw [zero]; rfl)))) _).trans rfl

#print axioms first_slot
#print axioms lookup_exact
end TableLookup
