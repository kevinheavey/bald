import MergeStringCases
import MergeStringPieces

/-! Two groups of strings, of which two segments share a pool, and a pool with an address. All that the theorems about merged strings assume
holds there. That the functions return is observed: the checker runs them. -/
open Aeneas Aeneas.Std Result bald_wasm_strings LinkBytes
open WasmLink.Meaning (pieceSize)
open MergeStringCases (slice number lay)
namespace MergeStrings.Example

theorem number_val {n : Nat} (h : n ≤ Std.Usize.max) : (number n).val = n := by
  have : n < 2^64 := by
    have top : Std.Usize.max < 2^64 := by rcases System.Platform.numBits_eq with w | w <;> simp [Std.Usize.max, Std.Usize.numBits, w]
    omega
  exact Nat.mod_eq_of_lt this

/-- What `lay` returns: all strings, one after another. -/
theorem lay_go : ∀ (names : List (Slice Std.U8)) (b : List Std.U8) (at_ : List Std.U64),
    names.foldl (init := (b, at_)) (fun (bytes, at_) n => (bytes ++ n.val ++ [0#u8], at_ ++ [number bytes.length])) =
      (b ++ joined (names.map (·.val)), at_ ++ (starts b.length (names.map (·.val))).map number) := by
  intro names
  induction names with
  | nil => intro b at_; simp [joined, starts]
  | cons n names ih =>
    intro b at_
    rw [List.foldl_cons, ih]
    simp [joined, starts, Nat.add_assoc]

/-- The stand-in for `lay_out` in `MergeStringCases` does what the theorems ask of it. -/
theorem laid : LaysOut (σ := Unit) := by
  intro par names bytes offsets h
  change (if _ : _ then _ else _) = _ at h
  have all := lay_go names.val [] []
  split at h
  next fits =>
    have e := Index.same h
    injection e with e1 e2
    subst e1 e2
    have b_ : (lay names.val).1 = joined (names.val.map (·.val)) := by unfold lay; rw [all]; simp
    have o_ : (lay names.val).2 = (starts 0 (names.val.map (·.val))).map number := by unfold lay; rw [all]; simp
    refine ⟨fun i n at_ => ?_, names.val.map (fun n : Slice Std.U8 => n.val), by simp, (Slice.from_val _ _).trans b_⟩
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    have here : (names.val.map (·.val))[i]? = some n.val := by rw [List.getElem?_map, at_]; rfl
    have cut : joined (names.val.map (·.val)) = joined ((names.val.map (·.val)).take i) ++ ((n.val ++ [0#u8]) ++ joined ((names.val.map (·.val)).drop (i+1))) := by
      conv => lhs; rw [← List.take_append_drop i (names.val.map (·.val)), joined_append, List.drop_eq_getElem_cons (by simpa using lt)]
      have : (names.val.map (·.val))[i]'(by simpa using lt) = n.val := (List.getElem?_eq_some_iff.mp here).2
      rw [this]; simp [joined]
    have small : (joined ((names.val.map (·.val)).take i)).length ≤ Std.Usize.max := by
      refine Nat.le_trans ?_ (b_ ▸ fits.1)
      rw [cut, List.length_append]; omega
    refine ⟨number (joined ((names.val.map (·.val)).take i)).length, ?_, ?_⟩
    · rw [show (alloc.vec.Vec.from _ fits.2).val = (lay names.val).2 from Slice.from_val _ _, o_, List.getElem?_map, starts_at _ _ _ (by simpa using lt)]; simp
    · rw [number_val small]
      rw [show (alloc.vec.Vec.from _ fits.1).val = (lay names.val).1 from Slice.from_val _ _, b_, cut, List.drop_left, List.take_append_of_le_length (by simp)]
      exact List.take_of_length_le (by simp)
  next => simp at h

/-- `a` and `bb` in one segment, `bb` in another, and `c` in one that has a pool of its own. -/
def groups : alloc.collections.btree.map.BTreeMap Str (alloc.vec.Vec (Key × Slice Std.U8)) alloc.alloc.Global :=
  ⟨[(toStr "a", .from [((0#usize, 0#usize), slice [97#u8, 0#u8, 98#u8, 98#u8, 0#u8]), ((1#usize, 0#usize), slice [98#u8, 98#u8, 0#u8])] (by simp; scalar_tac)),
    (toStr "b", .from [((0#usize, 1#usize), slice [99#u8, 0#u8])] (by simp; scalar_tac))], true⟩

/-- **The second segment starts inside the first pool, and no pool has an address yet.** -/
theorem merged {s : strings.Strings} (run : strings.Strings.merge none groups = ok (.Ok s)) : (∀ j : Nat, (s.pools.val[j]?).bind (·.base) = none) ∧
    ∃ (at_ : Std.Usize) (p : strings.Pieces) (pool : strings.Pool) (row : Std.U64 × Std.U64), strings.PieceIndex.get s.index (1#usize, 0#usize) = ok (some at_) ∧
      s.pieces.val[at_.val]? = some p ∧ p.pool.val = 0 ∧ s.pools.val[0]? = some pool ∧ p.offsets.val[0]? = some row ∧ row.2.val < pool.bytes.val.length := by
  obtain ⟨count, all⟩ := pools_ok laid run (by simp [groups])
  exact ⟨unplaced count all, start_ok (all 0 _ rfl).1 (key := (1#usize, 0#usize)) (segment := slice [98#u8, 98#u8, 0#u8]) (by simp) (by simp [slice])⟩

/-- A pool with `x`, `a` and `bb` at 100. -/
def pool : strings.Pool := ⟨"", ⟨slice [120#u8, 0#u8, 97#u8, 0#u8, 98#u8, 98#u8, 0#u8]⟩, some 100#u64⟩
def segment : List Std.U8 := [97#u8, 0#u8, 98#u8, 98#u8, 0#u8]
def pieces : strings.Pieces := ⟨0#usize, ⟨slice [(0#u64, 2#u64), (2#u64, 4#u64)]⟩, 5#u64⟩
def placed : strings.Strings := ⟨⟨slice [pool]⟩, .Sparse [((0#usize, 0#usize), 0#usize)], ⟨slice [pieces]⟩⟩

theorem rows : RowsOf pool.bytes.val segment pieces.offsets := by
  refine ⟨[[97#u8], [98#u8, 98#u8]], ⟨rfl, by simp⟩, rfl, ?_⟩
  change List.Forall₂ _ [(0#u64, 2#u64), (2#u64, 4#u64)] _
  exact .cons rfl (.cons rfl .nil)

/-- **The second `b` of a segment has an address, and the string from there on is in the pool.** -/
theorem piece {r : Option Std.U64} (run : strings.Strings.address placed (0#usize, 0#usize) 3#u64 = ok r) :
    ∃ (a : Std.U64) (q : Nat), r = some a ∧ a.val = 100+q ∧ q+pieceSize true (bytes segment) 3 ≤ 7 := by
  have index : strings.PieceIndex.get placed.index (0#usize, 0#usize) = ok (some 0#usize) := by
    simp [placed, strings.PieceIndex.get, hashbrown_1.map.HashMap.get, equivalent.Equivalent.Blanket.equivalent, core.borrow.Borrow.Blanket.borrow, Index.pair_eq', core.option.Option.copied]
  exact piece_ok index (p := pieces) (pool := pool) rfl rfl rfl (by change 100+7 ≤ _; scalar_tac) rfl rows (by decide) run

#print axioms merged
#print axioms piece
end MergeStrings.Example
