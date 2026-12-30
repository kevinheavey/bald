import WasmStrings
import PartialLoop

/-! `PieceIndex` is a map from segments to their rows, whether it stores them in a table or in a hash table. -/
open Aeneas Aeneas.Std Result bald_wasm_strings PartialLoop
namespace MergeStrings
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

namespace Index
abbrev Key := Std.Usize × Std.Usize
abbrev Place := core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner

theorem same {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-! ## In a table -/

/-- What a table has for an object and one of its items. -/
def cell (t : List (List (Option Place))) (k : Key) : Option Place :=
  (((t[k.1.val]?).bind fun r => if h : r.length ≤ Std.Usize.max then some (Slice.from r h) else none).bind (·.val[k.2.val]?)).join

theorem table_get (r : bald_wasm_values.values.IndexedValues Place) (k : Key) : bald_wasm_values.values.IndexedValues.get r k = ok (cell r.entries k) := by
  obtain ⟨o, i⟩ := k
  unfold cell
  cases e : (r.entries : List (List (Option Place)))[o.val]?.bind fun r => if h : r.length ≤ Std.Usize.max then some (Slice.from r h) else none with
  | none => simp [bald_wasm_values.values.IndexedValues.get, bald_ragged_table.RaggedTable.get, e, core.option.Try.branch, core.option.FromResidual.from_residual]
  | some s =>
    have : s[i]? = s.val[i.val]? := by simp
    cases e1 : s.val[i.val]? with
    | none => simp [bald_wasm_values.values.IndexedValues.get, bald_ragged_table.RaggedTable.get, e, e1, core.option.Try.branch, core.option.FromResidual.from_residual,
        core.slice.Slice.get, core.slice.index.Usize.get]
    | some x =>
      cases x <;> simp [bald_wasm_values.values.IndexedValues.get, bald_ragged_table.RaggedTable.get, e, e1, core.option.Try.branch, core.slice.Slice.get,
        core.slice.index.Usize.get, core.option.Option.as_ref]

theorem table_insert (r : bald_wasm_values.values.IndexedValues Place) (k : Key) (x : Place) :
    Gives (bald_wasm_values.values.IndexedValues.insert r k x) fun q => cell q.2.entries k = some x ∧ ∀ k', k' ≠ k → cell q.2.entries k' = cell r.entries k' := by
  obtain ⟨o, i⟩ := k
  unfold bald_wasm_values.values.IndexedValues.insert
  refine Gives.step fun ⟨s, back⟩ row => Gives.step fun ⟨old, set⟩ took => Gives.step fun ⟨a, b⟩ replaced => Gives.ret ?_
  cases same replaced
  unfold bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexMutUsizeSlice.index_mut at row
  split at row
  next line there =>
    split at row
    next small =>
      have row := (by simpa using row : Slice.from line small = s ∧ _ = back)
      obtain ⟨rfl, rfl⟩ := row
      unfold Slice.index_mut_usize at took
      obtain ⟨y, one, took⟩ := bound took
      have took := (by simpa using took : y = old ∧ _ = set)
      obtain ⟨rfl, rfl⟩ := took
      have lt : i.val < line.length := by
        unfold Slice.index_usize at one
        split at one
        · simp at one
        next z here => exact (List.getElem?_eq_some_iff.mp (by simpa using here : line[i.val]? = some z)).1
      have lo := (List.getElem?_eq_some_iff.mp there).1
      have size : (line.set i.val (some x)).length ≤ Std.Usize.max := by rw [List.length_set]; exact small
      refine ⟨?_, fun k' ne => ?_⟩
      · simp [cell, List.getElem?_set, lo, lt, size, small]
      · simp only [cell, Slice.set_val_eq, Slice.from_val]
        rw [List.getElem?_set]
        by_cases one : o.val = k'.1.val
        · have other : i.val ≠ k'.2.val := fun e => ne (Prod.ext (UScalar.eq_of_val_eq one.symm) (UScalar.eq_of_val_eq e.symm))
          rw [← one, ite_eq_left rfl, ite_eq_left lo, there]
          simp only [Option.bind_some, size, small, ↓reduceDIte, Slice.from_val]
          rw [List.getElem?_set, ite_eq_right other]
        · rw [ite_eq_right one]
    · simp at row
  · simp at row

/-! ## In a hash table -/

theorem pair_eq (a b : Key) : (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize).partialEqInst.eq a b = ok (decide (a = b)) := by
  obtain ⟨a, c⟩ := a
  obtain ⟨b, d⟩ := b
  by_cases x : a = b <;> by_cases y : c = d <;>
    simp [Pair.Insts.CoreCmpEq, core.tuple.PartialEqPair.eq, core.cmp.PartialEqUsize, liftFun2, lift, x, y]

theorem pair_eq' (a b : Key) : core.tuple.PartialEqPair.eq core.cmp.PartialEqUsize core.cmp.PartialEqUsize a b = ok (decide (a = b)) := pair_eq a b

/-- A place that isn't zero is one more than the number, also if a sum can wrap around. -/
theorem next_place {v n : Std.Usize} (h : v + 1#usize = ok n ∨ lift (Std.Usize.wrapping_add v 1#usize) = ok n) (ne : n.val ≠ 0) : n.val = v.val+1 := by
  rcases h with h | h
  · have := UScalar.add_equiv v 1#usize
    rw [h] at this
    simpa using this.2.1
  · have : n = Std.Usize.wrapping_add v 1#usize := (same h).symm
    subst this
    rw [Std.Usize.wrapping_add_val_eq] at ne ⊢
    have top := v.hBounds
    have one : (1#usize : Std.Usize).val = 1 := by simp
    rw [one] at ne ⊢
    change v.val < 2^_ at top
    have size : UScalar.size .Usize = 2^UScalarTy.Usize.numBits := by simp [UScalar.size, Std.Usize.size, Std.Usize.numBits]
    rw [size] at ne ⊢
    by_cases full : v.val+1 = 2^UScalarTy.Usize.numBits
    · rw [full, Nat.mod_self] at ne; exact absurd rfl ne
    · exact Nat.mod_eq_of_lt (by omega)

end Index

/-- The index is a map, however it is stored. -/
theorem index_ok (i j : strings.PieceIndex) (k : Index.Key) (v : Std.Usize) (h : strings.PieceIndex.insert i k v = ok j) :
    ∀ k', strings.PieceIndex.get j k' = if k' = k then ok (some v) else strings.PieceIndex.get i k' := by
  intro k'
  cases i with
  | Dense t =>
    unfold strings.PieceIndex.insert at h
    dsimp only at h
    obtain ⟨n, one, h⟩ := bound h
    obtain ⟨o, two, h⟩ := bound h
    obtain ⟨z, three, h⟩ := bound h
    obtain ⟨⟨old, t'⟩, four, h⟩ := bound h
    cases Index.same h
    obtain ⟨here, others⟩ := Index.table_insert _ _ _ _ four
    unfold strings.PieceIndex.get
    dsimp only
    rw [Index.table_get, Index.table_get]
    by_cases e : k' = k
    · subst e
      rw [here, ite_eq_left rfl]
      simp only [core.num.nonzero.NonZero.new] at two
      cases Index.same two
      split at three
      · simp [core.option.Option.unwrap] at three
      next ne =>
      have z_ : z = ⟨⟨n, ne⟩⟩ := by simpa [core.option.Option.unwrap, eq_comm] using three
      subst z_
      have n_ := Index.next_place (by first | exact .inl one | exact .inr one) ne
      obtain ⟨w, sub, wrapped, w_⟩ := Straight.minusSize n 1#usize (by simp; omega)
      have : w = v := UScalar.eq_of_val_eq (by rw [w_, n_]; simp)
      subst this
      simp [core.option.Option.map, strings.PieceIndex.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared1NonZeroUsizeNonZeroUsizeInnerUsize,
        strings.PieceIndex.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared1NonZeroUsizeNonZeroUsizeInnerUsize.call_once, sub, wrapped, lift]
    · rw [others k' e, ite_eq_right e]
  | Sparse t =>
    unfold strings.PieceIndex.insert at h
    dsimp only at h
    obtain ⟨⟨old, t'⟩, four, h⟩ := bound h
    cases Index.same h
    unfold hashbrown_1.map.HashMap.insert at four
    obtain ⟨old', _, four⟩ := bound four
    cases Index.same four
    unfold strings.PieceIndex.get hashbrown_1.map.HashMap.get
    dsimp only
    rw [List.foldr_cons]
    simp only [equivalent.Equivalent.Blanket, equivalent.Equivalent.Blanket.equivalent, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow,
      bind_tc_ok, Pair.Insts.CoreCmpEq, Index.pair_eq']
    by_cases e : k' = k
    · simp [e, core.option.Option.copied]
    · simp [e]

#print axioms index_ok
end MergeStrings
