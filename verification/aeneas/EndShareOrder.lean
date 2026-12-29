import WasmRun
import EndShareLines
import ParLaws
import StringTail

/-! The order of names in the table: by their last eight bytes, then by those before. The sorts need it to be a strict weak order. -/
open Aeneas Aeneas.Std Result ControlFlow bald_string_tail
open EndShareLines (lex)
namespace EndShareOrder
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
open WasmRun

/-- The bytes before the last eight. -/
def rest (l : Slice Std.U8) : Slice Std.U8 := .from (l.val.take (l.val.length-8)) (by rw [List.length_take]; exact (Nat.min_le_right _ _).trans l.property)

theorem overwrite {α : Type} (a b : List α) (h : b.length = a.length) : a.setSlice! 0 b = b := by
  unfold List.setSlice!
  simp [h]

theorem less (x : Std.Usize) : (core.num.Usize.saturating_sub x 8#usize).val = x.val-8 := by
  have small : x.val < 2^UScalarTy.Usize.numBits := x.bv.isLt
  change (BitVec.ofNat UScalarTy.Usize.numBits (max 0 (x.val-8))).toNat = _
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (show max 0 (x.val-8) ≤ x.val by omega) small)).trans (by omega)

theorem last_word_ok (l : Slice Std.U8) : ∃ w, last_word l = ok w ∧
    ∀ arr : Array Std.U8 8#usize, 8 ≤ l.val.length → arr.val = l.val.drop (l.val.length-8) → w = core.num.U64.from_le_bytes arr := by
  have cap := l.property
  have eight : (8#usize : Std.Usize).val = 8 := rfl
  let i1 := core.num.Usize.saturating_sub (Slice.len l) 8#usize
  have i1_ : i1.val = l.val.length-8 := less _
  let tail : Slice Std.U8 := .from (l.val.drop i1.val) (by simp; omega)
  have tail_ : tail.val.length = min 8 l.val.length := by simp [tail, i1_]; omega
  obtain ⟨i3, run3, wrapped, three⟩ := Straight.minusSize 8#usize (Slice.len tail) (by show tail.val.length ≤ 8; omega)
  have i3_ : i3.val = 8-tail.val.length := three
  let word0 : Array Std.U8 8#usize := Array.repeat 8#usize 0#u8
  have zeros : word0.val = List.replicate 8 0#u8 := rfl
  let filled : Slice Std.U8 := .from (word0.to_slice.val.setSlice! i3.val tail.val) (by rw [List.length_setSlice!]; exact word0.to_slice.property)
  have is : last_word l = ok (core.num.U64.from_le_bytes (Array.from_slice word0 filled)) := by
    unfold last_word
    dsimp only
    rw [show lift (core.num.Usize.saturating_sub (Slice.len l) 8#usize) = ok i1 from rfl, bind_ok]
    have one : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) l ⟨i1⟩ = ok tail := by
      change core.slice.index.SliceIndexRangeFromUsizeSlice.index _ _ = _
      unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index
      rw [ite_eq_left (by show i1.val ≤ l.val.length; omega)]
      rfl
    rw [one, bind_ok]
    first | rw [run3, bind_ok] | rw [lift, wrapped, bind_ok]
    have two : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) word0 ⟨i3⟩ =
        ok (.from (word0.to_slice.val.drop i3.val) (by rw [List.length_drop]; have := word0.to_slice.property; omega), fun o => Array.from_slice word0 (.from (word0.to_slice.val.setSlice! i3.val o.val) (by rw [List.length_setSlice!]; exact word0.to_slice.property))) := by
      unfold core.array.Array.index_mut
      change (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut _ _ >>= _) = _
      unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
      rw [ite_eq_left (by show i3.val ≤ 8; omega)]
      dsimp only
      rw [bind_tc_ok]
      rfl
    rw [two, bind_ok]
    simp only [uncurry_apply_pair]
    have three' : core.slice.Slice.copy_from_slice core.marker.CopyU8 (Slice.from (word0.to_slice.val.drop i3.val) (by rw [List.length_drop]; have := word0.to_slice.property; omega)) tail = ok tail := by
      unfold core.slice.Slice.copy_from_slice
      rw [ite_eq_left]
      apply UScalar.eq_of_val_eq
      show (Slice.from _ _).val.length = tail.val.length
      rw [Slice.from_val, List.length_drop]
      show 8-i3.val = _
      omega
    rw [three', bind_ok]
  refine ⟨_, is, fun arr le same_ => ?_⟩
  congr 1
  have i3z : i3.val = 0 := by omega
  have whole : filled.val = tail.val := by
    simp only [filled, Slice.from_val, i3z]
    exact overwrite _ _ (by rw [tail_]; show _ = 8; omega)
  apply (Array.eq_iff _ _).mpr
  rw [Array.from_slice_val _ _ (by rw [whole]; show _ = 8; omega), whole, same_]
  simp [tail, i1_]

noncomputable def word (l : Slice Std.U8) : Nat := (last_word_ok l).choose.val

/-- What a name is compared by. -/
noncomputable def words (l : Slice Std.U8) : List Nat :=
  if 8 ≤ l.val.length then word l :: 8 :: words (rest l) else [word l, l.val.length]
termination_by l.val.length
decreasing_by simp [rest]; omega

theorem run_word (l : Slice Std.U8) : ∃ w, last_word l = ok w ∧ w.val = word l := ⟨_, (last_word_ok l).choose_spec.1, rfl⟩

theorem reversed_ok (n : Nat) : ∀ (a b : Slice Std.U8), a.val.length = n → reversed_cmp_loop a b = ok (lex (words a) (words b)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b size
    unfold reversed_cmp_loop
    rw [unroll]
    dsimp only
    unfold reversed_cmp_loop.body
    unfold core.slice.Slice.split_last_chunk
    have eight : (8#usize : Std.Usize).val = 8 := rfl
    simp only [eight]
    obtain ⟨wa, ra, va⟩ := run_word a
    obtain ⟨wb, rb, vb⟩ := run_word b
    have short : ∀ x y : Slice Std.U8, ¬ (8 ≤ x.val.length ∧ 8 ≤ y.val.length) → ∀ wx wy : Std.U64, wx.val = word x → wy.val = word y →
        core.cmp.Ordering.then_with reversed_cmp.closure.Insts.CoreOpsFunctionFnOnceTupleOrdering (core.cmp.impls.OrdU64.cmp wx wy) (x, y) =
          ok (lex (words x) (words y)) := by
      intro x y no wx wy hx hy
      have first : ∀ z : Slice Std.U8, ∃ t, words z = word z :: min 8 z.val.length :: t ∧ (z.val.length < 8 → t = []) := by
        intro z
        rw [words]
        split
        · next h => exact ⟨_, by rw [Nat.min_eq_left h], fun lt => by omega⟩
        · next h => exact ⟨_, by rw [Nat.min_eq_right (by omega)], fun _ => rfl⟩
      obtain ⟨t, ex, tx⟩ := first x
      obtain ⟨u, ey, ty⟩ := first y
      rw [ex, ey]
      have o : core.cmp.impls.OrdU64.cmp wx wy = compare (word x) (word y) := by rw [← hx, ← hy]
      rw [o]
      unfold lex
      rcases Nat.lt_trichotomy (word x) (word y) with h | h | h
      · rw [Nat.compare_eq_lt.mpr h, ite_eq_left h]; rfl
      · rw [Nat.compare_eq_eq.mpr h, ite_eq_right (by omega), ite_eq_right (by omega)]
        show ok (compare x.val.length y.val.length) = _
        unfold lex
        rcases Nat.lt_trichotomy x.val.length y.val.length with k | k | k
        · rw [Nat.compare_eq_lt.mpr k, ite_eq_left (by omega)]
        · rw [Nat.compare_eq_eq.mpr k, ite_eq_right (by omega), ite_eq_right (by omega), tx (by omega), ty (by omega)]; rfl
        · rw [Nat.compare_eq_gt.mpr k, ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [Nat.compare_eq_gt.mpr h, ite_eq_right (by omega), ite_eq_left h]; rfl
    by_cases la : 8 ≤ a.val.length
    · by_cases lb : 8 ≤ b.val.length
      · rw [dite_eq_left la, dite_eq_left lb]
        rw [bind_ok, bind_ok]
        dsimp only
        have same_word : ∀ x : Slice Std.U8, 8 ≤ x.val.length → ∀ arr : Array Std.U8 8#usize, arr.val = x.val.drop (x.val.length-8) →
            (core.num.U64.from_le_bytes arr).val = word x := fun x le arr is => by
          rw [← (last_word_ok x).choose_spec.2 arr le is]; rfl
        have one := same_word a la (Array.from (a.val.drop (a.val.length-8)) (by rw [List.length_drop]; show _ = 8; omega)) (Array.from_val _ _)
        have two := same_word b lb (Array.from (b.val.drop (b.val.length-8)) (by rw [List.length_drop]; show _ = 8; omega)) (Array.from_val _ _)
        have wa_ : words a = word a :: 8 :: words (rest a) := by rw [words, ite_eq_left la]
        have wb_ : words b = word b :: 8 :: words (rest b) := by rw [words, ite_eq_left lb]
        rw [wa_, wb_, ← one, ← two]
        unfold lift
        simp only [uncurry_apply_pair]
        rw [bind_ok, bind_ok, bind_ok]
        generalize core.num.U64.from_le_bytes _ = x
        generalize core.num.U64.from_le_bytes _ = y
        rw [show core.cmp.impls.OrdU64.cmp x y = compare x.val y.val from rfl]
        unfold lex
        rcases Nat.lt_trichotomy x.val y.val with h | h | h
        · rw [Nat.compare_eq_lt.mpr h, ite_eq_left h]; dsimp only; rw [bind_tc_ok]
        · rw [Nat.compare_eq_eq.mpr h, ite_eq_right (by omega), ite_eq_right (by omega)]
          dsimp only
          rw [bind_tc_ok]
          have next_ := ih (rest a).val.length (by simp [rest]; omega) (rest a) (rest b) rfl
          unfold lex
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ← next_]
          rfl
        · rw [Nat.compare_eq_gt.mpr h, ite_eq_right (by omega), ite_eq_left h]; dsimp only; rw [bind_tc_ok]
      · rw [dite_eq_left la, dite_eq_right lb]
        rw [bind_ok, bind_ok]
        dsimp only
        rw [ra, rb, bind_ok, bind_ok, lift, bind_ok, short a b (by omega) wa wb va vb, bind_ok]
        simp only [uncurry_apply_pair, bind_tc_ok]
    · rw [dite_eq_right la]
      rw [bind_ok]
      split <;> rw [bind_ok] <;> dsimp only <;>
        rw [ra, rb, bind_ok, bind_ok, lift, bind_ok, short a b (by omega) wa wb va vb, bind_ok, bind_tc_ok]

/-- What the sorts compare a row by. -/
noncomputable def key (names : Slice (Slice Std.U8)) (k : Std.U64 × Std.U32) : List Nat :=
  k.1.val :: ((names.val[k.2.val]?).map fun n => words (rest n)).getD []

theorem compare_ok {names : Slice (Slice Std.U8)} {a b : Std.U64 × Std.U32} (ha : a.2.val < names.val.length) (hb : b.2.val < names.val.length) :
    lay_out.closure_1.Insts.CoreOpsFunctionFnPairShared5PairU64U32Shared6PairU64U32Ordering.call names (a, b) = ok (lex (key names b) (key names a)) := by
  have cut : ∀ k : Std.U64 × Std.U32, k.2.val < names.val.length → ∃ n, names.val[k.2.val]? = some n ∧
      lay_out.closure_1.closure.Insts.CoreOpsFunctionFnTupleU32Shared7SliceU8.call names k.2 = ok (rest n) := by
    intro k lt
    refine ⟨names.val[k.2.val], List.getElem?_eq_getElem lt, ?_⟩
    unfold lay_out.closure_1.closure.Insts.CoreOpsFunctionFnTupleU32Shared7SliceU8.call lift
    have cast_ : (UScalar.cast .Usize k.2).val = k.2.val := by scalar_tac
    have there : Slice.index_usize names (UScalar.cast .Usize k.2) = ok names.val[k.2.val] := by
      unfold Slice.index_usize
      rw [show names[UScalar.cast .Usize k.2]? = some names.val[k.2.val] from by
        show names.val[(UScalar.cast .Usize k.2).val]? = _
        rw [cast_]; exact List.getElem?_eq_getElem lt]
    rw [bind_ok, there, bind_ok, bind_ok]
    change core.slice.index.SliceIndexRangeToUsizeSlice.index _ _ = _
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
    have size := less (Slice.len names.val[k.2.val])
    have len_ : (Slice.len names.val[k.2.val]).val = names.val[k.2.val].val.length := rfl
    rw [ite_eq_left (by show (core.num.Usize.saturating_sub _ _).val ≤ names.val[k.2.val].val.length; omega)]
    congr 1
    apply (Slice.eq_iff _ _).mpr
    simp [rest, List.slice, size, len_]
  obtain ⟨na, ea, ra⟩ := cut a ha
  obtain ⟨nb, eb, rb⟩ := cut b hb
  obtain ⟨wa, ia⟩ := a
  obtain ⟨wb, ib⟩ := b
  unfold lay_out.closure_1.Insts.CoreOpsFunctionFnPairShared5PairU64U32Shared6PairU64U32Ordering.call key
  rw [ea, eb]
  dsimp only [Option.map, Option.getD]
  unfold lift
  simp only [uncurry_apply_pair]
  rw [bind_ok, show core.cmp.impls.OrdU64.cmp wb wa = compare wb.val wa.val from rfl]
  unfold lex
  rcases Nat.lt_trichotomy wb.val wa.val with h | h | h
  · rw [Nat.compare_eq_lt.mpr h, ite_eq_left h]; rfl
  · rw [Nat.compare_eq_eq.mpr h, ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold core.cmp.Ordering.then_with
    dsimp only
    unfold lay_out.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleOrdering.call_once
    simp only [uncurry_apply_pair]
    rw [rb, bind_ok, ra, bind_ok]
    exact reversed_ok _ _ _ rfl
  · rw [Nat.compare_eq_gt.mpr h, ite_eq_right (by omega), ite_eq_left h]; rfl

/-- **The comparison of rows is a strict weak order.** -/
theorem ordered {names : Slice (Slice Std.U8)} {xs : List (Std.U64 × Std.U32)} (inside : ∀ k ∈ xs, k.2.val < names.val.length)
    {cmp} (is : ∀ a b, cmp a b = lay_out.closure_1.Insts.CoreOpsFunctionFnPairShared5PairU64U32Shared6PairU64U32Ordering.call names (a, b)) :
    bald_par.sort.Order cmp xs fun a b => decide (lex (key names b) (key names a) = .lt) := by
  refine ⟨fun a ha b hb => ⟨_, (is a b).trans (compare_ok (inside a ha) (inside b hb)), by simp⟩, fun a _ b _ h => ?_, fun a _ b _ c _ h k => ?_⟩
  · have := (EndShareLines.lex_swap _ _).mp (of_decide_eq_true h)
    simp [this]
  · simp only [decide_eq_false_iff_not] at h k ⊢
    exact EndShareLines.lex_trans _ _ _ k h

end EndShareOrder
