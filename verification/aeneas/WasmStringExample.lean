import RunForward
import MergeStringPieces

/-! Two segments of a section with the strings `ab` and `b`, whose pool has `b` as the end of `ab`. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_strings RunForward
namespace WasmStringExample
open MergeStrings

macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h

instance foreign : Foreign Unit where

/-- The table of the only names that there are. The proofs about `lay_out` are elsewhere. -/
def table (names : Slice (Slice Std.U8)) : Result (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U64) :=
  if names.val.map (·.val) = [[97#u8, 98#u8], [98#u8]] then ok (⟨slice [97#u8, 98#u8, 0#u8]⟩, ⟨slice [0#u64, 1#u64]⟩) else fail .panic
instance calls : Calls Unit where
  function0 _ := ok 0#u64
  function1 _ names _ := table names
  function2 _ := ok (.Sparse [])

def groups : alloc.collections.btree.map.BTreeMap Str (alloc.vec.Vec (Key × Slice Std.U8)) alloc.alloc.Global :=
  ⟨[(slice [97#u8], ⟨slice [((0#usize, 0#usize), slice [97#u8, 98#u8, 0#u8]), ((1#usize, 0#usize), slice [98#u8, 0#u8])]⟩)], true⟩

theorem named : String.fromUTF8? ⟨#[97]⟩ = some "a" := rfl

/-- The pool, at no address yet or at one. -/
def pool (base : Option Std.U64) : strings.Pool := ⟨"a", ⟨slice [97#u8, 98#u8, 0#u8]⟩, base⟩
/-- The strings of the second segment are at offset 1 of the pool. -/
def one : strings.Pieces := ⟨0#usize, ⟨slice [(0#u64, 0#u64)]⟩, 3#u64⟩
def two : strings.Pieces := ⟨0#usize, ⟨slice [(0#u64, 1#u64)]⟩, 2#u64⟩
def strings_ (base : Option Std.U64) : strings.Strings :=
  ⟨⟨slice [pool base]⟩, .Sparse [((1#usize, 0#usize), 1#usize), ((0#usize, 0#usize), 0#usize)], ⟨slice [one, two]⟩⟩

theorem merged : strings.Strings.merge none groups = ok (.Ok (strings_ none)) := by
  set_option maxRecDepth 100000 in
  forward [groups, slice, bald_name_table.hash_bytes, bald_string_tail.lay_out, strings.PieceIndex.new, table, calls, named, strings_, pool, one, two]

theorem laid : LaysOut (σ := Unit) := by
  intro par names bytes offsets run
  change table names = _ at run
  unfold table at run
  split at run
  · next is =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    have texts (i : Nat) (n : Slice Std.U8) (at_ : names.val[i]? = some n) : [[97#u8, 98#u8], [98#u8]][i]? = some n.val := by
      rw [← is, List.getElem?_map, at_]; rfl
    have bytes_ : (⟨slice [97#u8, 98#u8, 0#u8]⟩ : alloc.vec.Vec Std.U8).val = [97#u8, 98#u8, 0#u8] := Slice.from_val _ _
    have offsets_ : (⟨slice [0#u64, 1#u64]⟩ : alloc.vec.Vec Std.U64).val = [0#u64, 1#u64] := Slice.from_val _ _
    rw [bytes_, offsets_]
    refine ⟨fun i n at_ => ?_, [[97#u8, 98#u8]], fun n mem => ?_, rfl⟩
    · have := texts i n at_
      match i with
      | 0 => rw [← Option.some.inj this]; exact ⟨_, rfl, rfl⟩
      | 1 => rw [← Option.some.inj this]; exact ⟨_, rfl, rfl⟩
      | _+2 => cases this
    · cases List.mem_singleton.mp mem
      have : [97#u8, 98#u8] ∈ names.val.map (·.val) := by rw [is]; exact .head _
      simpa using this
  · simp at run

/-- Both segments are in the pool, which has no address yet. The loader finds the second one's string at 1025 once the pool is at 1024. -/
theorem found : (∀ j : Nat, ((strings_ none).pools.val[j]?).bind (·.base) = none) ∧
    (∃ row : Std.U64 × Std.U64, two.offsets.val[0]? = some row ∧ row.2.val < 3) ∧ ∃ (a : Std.U64) (q : Nat),
    strings.Strings.address (strings_ (some 1024#u64)) (1#usize, 0#usize) 0#u64 = ok (some a) ∧ a.val = 1024+q ∧
      q+WasmLink.Meaning.pieceSize true (LinkBytes.bytes [98#u8, 0#u8]) 0 ≤ 3 := by
  obtain ⟨count, all⟩ := pools_ok laid merged (by decide)
  have pools_ (base : Option Std.U64) : (strings_ base).pools.val = [pool base] := Slice.from_val _ _
  have pieces_ (base : Option Std.U64) : (strings_ base).pieces.val = [one, two] := Slice.from_val _ _
  have bytes_ (base : Option Std.U64) : (pool base).bytes.val = [97#u8, 98#u8, 0#u8] := Slice.from_val _ _
  have segment : (slice [98#u8, 0#u8]).val = [98#u8, 0#u8] := Slice.from_val _ _
  have index (base : Option Std.U64) : strings.PieceIndex.get (strings_ base).index (1#usize, 0#usize) = ok (some 1#usize) := by forward [strings_]
  have second : ((1#usize, 0#usize), slice [98#u8, 0#u8]) ∈ (groups.entries[0]'(by decide)).2.val := by
    refine (congrArg (_ ∈ ·) (Slice.from_val [((0#usize, 0#usize), slice [97#u8, 98#u8, 0#u8]), ((1#usize, 0#usize), slice [98#u8, 0#u8])] (by small))).mpr ?_
    exact .tail _ (.head _)
  -- What the merge says of the second segment.
  have rows : RowsOf (pool none).bytes.val [98#u8, 0#u8] two.offsets := by
    obtain ⟨p, there, -, held⟩ := (all 0 _ rfl).1
    rw [pools_] at there
    obtain rfl := Option.some.inj there
    obtain ⟨at_, q, found, piece, -, -, rows⟩ := held (1#usize, 0#usize) (slice [98#u8, 0#u8]) second
    rw [index] at found
    obtain rfl := Option.some.inj (Result.ok_injective found)
    rw [pieces_] at piece
    obtain rfl := Option.some.inj piece
    rwa [segment] at rows
  rw [bytes_] at rows
  have run : strings.Strings.address (strings_ (some 1024#u64)) (1#usize, 0#usize) 0#u64 = ok (some 1025#u64) := by
    forward [strings_, pool, one, two, slice]
  obtain ⟨a, q, is, a_, le⟩ := piece_ok (index _) (by rw [pieces_]; rfl) (by rw [pools_]; rfl) rfl (by rw [bytes_, Std.U64.max_eq]; decide) rfl
    (by rw [bytes_]; exact rows) (segment := [98#u8, 0#u8]) (by decide) run
  refine ⟨unplaced count all, ?_, a, q, is ▸ run, a_, by rw [bytes_] at le; exact le⟩
  obtain ⟨at_, p, pool_, row, found, piece, -, there, first, inside⟩ := start_ok (all 0 _ rfl).1 second (by rw [segment]; exact List.cons_ne_nil _ _)
  rw [index] at found
  obtain rfl := Option.some.inj (Result.ok_injective found)
  rw [pieces_] at piece
  obtain rfl := Option.some.inj piece
  rw [pools_] at there
  obtain rfl := Option.some.inj there
  exact ⟨row, first, by rw [bytes_] at inside; exact inside⟩

#print axioms found

end WasmStringExample
