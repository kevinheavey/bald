import WasmRun
import CollectRuns
import EndShareLines
import StringTail

/-! One piece of the table of strings: the names that own their bytes, one after the other, and where each name starts. -/
open Aeneas Aeneas.Std Result ControlFlow bald_string_tail
open EndShareLines (owns packed last)
namespace EndShareWrite
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
open WasmRun CollectRuns

abbrev Key := Std.U64 × Std.U32
abbrev Name := List Std.U8

theorem size_ : UScalar.size .Usize = Std.Usize.max+1 := by
  have := Nat.one_le_two_pow (n := UScalarTy.Usize.numBits)
  rw [← UScalar.max_USize_eq, UScalar.size, UScalar.max]
  exact (Nat.sub_add_cancel this).symm

/-- A sum that may lose its carry. -/
theorem sum {x y z : Std.Usize} (h : x + y = ok z ∨ lift (Std.Usize.wrapping_add x y) = ok z) :
    z.val = x.val+y.val ∨ Std.Usize.max < x.val+y.val ∧ z.val = x.val+y.val-(Std.Usize.max+1) := by
  by_cases le : x.val+y.val ≤ Std.Usize.max
  · exact .inl (plus h le)
  · refine .inr ⟨by omega, ?_⟩
    rcases h with h | h
    · obtain ⟨w, run, -⟩ : ∃ w, (x + y : Result Std.Usize) = ok w ∧ True := ⟨z, h, trivial⟩
      have := Std.UScalar.add_equiv x y
      rw [h] at this
      simp at this
      scalar_tac
    · rw [lifted h, Std.Usize.wrapping_add_val_eq]
      have := x.hBounds; have := y.hBounds
      rw [size_, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt]
      have := size_
      simp only [UScalar.size] at this
      omega

theorem diff {x y z : Std.Usize} (h : x - y = ok z ∨ lift (Std.Usize.wrapping_sub x y) = ok z) :
    y.val ≤ x.val ∧ z.val = x.val-y.val ∨ x.val < y.val ∧ z.val = x.val+(Std.Usize.max+1)-y.val := by
  by_cases le : y.val ≤ x.val
  · exact .inl ⟨le, minus h le⟩
  · refine .inr ⟨by omega, ?_⟩
    rcases h with h | h
    · have := Std.UScalar.sub_equiv x y
      rw [h] at this
      simp at this
      scalar_tac
    · rw [lifted h, Std.Usize.wrapping_sub_val_eq]
      have := x.hBounds; have := y.hBounds
      have := size_
      simp only [UScalar.size] at this
      rw [size_, Nat.mod_eq_of_lt] <;> omega

theorem index_at {α : Type} {v : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize v i = ok x) : v.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · next e => cases same h; exact e

/-- The names in the order of the table. -/
def lines (names : Slice (Slice Std.U8)) (sorted : Slice Key) : List Name :=
  sorted.val.map fun k => ((names.val[k.2.val]?).map (·.val)).getD []

theorem name_ok {names : Slice (Slice Std.U8)} {sorted : Slice Key} {i : Std.Usize} {s : Slice Std.U8}
    (h : pack.closure.Insts.CoreOpsFunctionFnTupleUsizeShared4SliceU8.call (names, sorted) i = ok s) :
    (lines names sorted)[i.val]? = some s.val ∧ ∃ k, sorted.val[i.val]? = some k ∧ names.val[k.2.val]? = some s := by
  unfold pack.closure.Insts.CoreOpsFunctionFnTupleUsizeShared4SliceU8.call at h
  unbind h with ⟨w, id⟩, h1
  simp only [uncurry_apply_pair] at h
  unbind h with j, h2
  have k := index_at h1
  have n := index_at h
  have : j.val = id.val := by rw [lifted h2]; scalar_tac
  rw [this] at n
  exact ⟨by simp [lines, k, n], _, k, n⟩

theorem owner_ok {names : Slice (Slice Std.U8)} {sorted : Slice Key} {i : Std.Usize} {b : Bool} {n : Name} (at_ : (lines names sorted)[i.val]? = some n)
    (h : pack.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool.call (names, sorted) i = ok b) :
    b = owns (last none ((lines names sorted).take i.val)) n := by
  unfold pack.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool.call at h
  split at h
  · next zero =>
    cases same h
    subst zero
    simp [last, owns]
  · next nonzero =>
    unbind h with j, h1
    unbind h with p, h2
    unbind h with s, h3
    unbind h with e, h4
    have pos : 1 ≤ i.val := by scalar_tac
    have back := minus (by first | exact .inl h1 | exact .inr h1) (by simpa using pos)
    have one := (name_ok h2).1
    cases at_.symm.trans (name_ok h3).1
    have before : last none ((lines names sorted).take i.val) = some p.val := by
      rw [show i.val = j.val+1 by simp at back; omega, List.take_add_one, one]
      simp [last]
    rw [before, ← same h]
    unfold core.slice.Slice.ends_with at h4
    simp only [owns]
    have injective : Function.Injective (List.map (UScalar.val (ty := .U8))) :=
      List.map_injective_iff.mpr fun _ _ h => UScalar.eq_of_val_eq h
    split at h4
    · next le =>
      rw [core.slice.cmp.PartialEqSlice.eq_u8, Slice.from_val] at h4
      rw [← same h4, Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, List.isSuffixOf_iff_suffix, List.suffix_iff_eq_drop, Bool.not_eq_eq_eq_not,
        Bool.not_true, ← Bool.not_eq_true]
      simp [injective.eq_iff, ← List.map_drop]
    · next gt =>
      cases same h4
      have : ¬ s.val <:+ p.val := fun e => gt (by simpa using e.length_le)
      simpa [Bool.eq_false_iff, List.isSuffixOf_iff_suffix] using this

/-- What these names add. -/
abbrev adds (ls : List Name) (a b : Nat) : List Std.U8 := packed 0#u8 (last none (ls.take a)) ((ls.drop a).take (b-a))

theorem adds_cons {ls : List Name} {a b : Nat} {n : Name} (at_ : ls[a]? = some n) (lt : a < b) :
    adds ls a b = (if owns (last none (ls.take a)) n then n ++ [0#u8] else []) ++ adds ls (a+1) b := by
  have drop_ : ls.drop a = n :: ls.drop (a+1) := by
    obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.mp at_
    rw [List.drop_eq_getElem_cons h, e]
  have take_ : last none (ls.take (a+1)) = some n := by rw [List.take_add_one, at_]; simp [last]
  unfold adds
  rw [drop_, show b-a = (b-(a+1))+1 by omega, List.take_succ_cons, packed, take_]

theorem adds_self (ls : List Name) {a b : Nat} (h : b ≤ a) : adds ls a b = [] := by
  unfold adds; rw [Nat.sub_eq_zero_of_le h]; rfl

/-- A name and its zero in the room. -/
theorem put {α : Type} (room : List α) (used : Nat) (nm : List α) (zero : α) (fits : used+nm.length < room.length) :
    (room.setSlice! used nm).set (used+nm.length) zero = room.take used ++ (nm ++ [zero]) ++ room.drop (used+nm.length+1) := by
  have whole : room.setSlice! used nm = (room.take used ++ nm) ++ room.drop (used+nm.length) := by
    unfold List.setSlice!
    dsimp only
    rw [Nat.min_eq_left (by omega), List.take_length]
  have size : (room.take used ++ nm).length = used+nm.length := by simp; omega
  rw [whole, List.set_append_right _ _ (by omega), size, Nat.sub_self, List.drop_eq_getElem_cons fits, List.set_cons_zero]
  simp [List.append_assoc]

/-- **What `write` leaves in its room.** `si` says where each name starts, if the sums fit. -/
theorem fill_ok {names : Slice (Slice Std.U8)} {sorted : Slice Key} {si : bald_parallel_write.SharedInit Std.U64} {base hi : Std.Usize}
    (d : Nat) {lo used used' : Std.Usize} {room room' : Slice (core.mem.maybe_uninit.MaybeUninit Std.U8)} (count : hi.val-lo.val = d) (inside : used.val ≤ room.val.length)
    (run : pack.closure_4.Insts.CoreOpsFunctionFnTuplePairUsizeMut20SliceMaybeUninitU8Tuple.call_loop (names, sorted) (names, sorted) si sorted
      ⟨lo, hi⟩ room base used = ok (room', used')) :
    let new := adds (lines names sorted) lo.val hi.val
    used'.val = used.val+new.length ∧ used'.val ≤ room.val.length ∧
      room'.val = room.val.take used.val ++ new.map some ++ room.val.drop (used.val+new.length) ∧
      ∀ j, lo.val ≤ j → j < hi.val → ∃ k n, sorted.val[j]? = some k ∧ (lines names sorted)[j]? = some n ∧ ∃ (slot : Std.Usize) (o : Std.U64),
        slot.val = k.2.val ∧ si slot o = true ∧
        (let size := base.val+used.val+(adds (lines names sorted) lo.val (j+1)).length
         size ≤ Std.Usize.max → n.length+1 ≤ size → o.val = size-1-n.length) := by
  induction d generalizing lo used room with
  | zero =>
    unfold pack.closure_4.Insts.CoreOpsFunctionFnTuplePairUsizeMut20SliceMaybeUninitU8Tuple.call_loop at run
    rw [unroll] at run
    unbind run with x, hx
    unfold pack.closure_4.Insts.CoreOpsFunctionFnTuplePairUsizeMut20SliceMaybeUninitU8Tuple.call_loop.body at hx
    unbind hx with ⟨o, it⟩, h1
    simp only [uncurry_apply_pair] at hx
    rcases range_step h1 with ⟨lt, -⟩ | ⟨le, rfl⟩
    · omega
    cases same hx
    cases same run
    rw [adds_self _ le]
    refine ⟨rfl, inside, by simp, fun j a b => by omega⟩
  | succ d ih =>
    unfold pack.closure_4.Insts.CoreOpsFunctionFnTuplePairUsizeMut20SliceMaybeUninitU8Tuple.call_loop at run
    rw [unroll] at run
    unbind run with x, hx
    unfold pack.closure_4.Insts.CoreOpsFunctionFnTuplePairUsizeMut20SliceMaybeUninitU8Tuple.call_loop.body at hx
    unbind hx with ⟨o, it⟩, h1
    simp only [uncurry_apply_pair] at hx
    rcases range_step h1 with ⟨lt, rfl, next, rfl, up⟩ | ⟨le, -⟩
    rotate_left
    · omega
    dsimp only at hx
    unbind hx with nm, h2
    unbind hx with own, h3
    unbind hx with ⟨room1, used1⟩, h4
    simp only [uncurry_apply_pair] at hx
    obtain ⟨line, k, key, _⟩ := name_ok h2
    have own_ := owner_ok line h3
    have part := adds_cons line lt
    rw [← own_] at part
    have wrote : used1.val = used.val+(if own then nm.val ++ [0#u8] else []).length ∧ used1.val ≤ room.val.length ∧
        room1.val = room.val.take used.val ++ (if own then nm.val ++ [0#u8] else []).map some ++ room.val.drop used1.val := by
      cases own with
      | false => cases same h4; simp [inside]
      | true =>
        simp only [ite_true] at h4 ⊢
        unbind h4 with i1, h5
        unbind h4 with ⟨s1, back1⟩, h6
        unbind h4 with ⟨s2, back2⟩, h7
        simp only [uncurry_apply_pair] at h4
        unbind h4 with i3, h8
        unbind h4 with used2, h9
        unbind h4 with i4, h10
        unbind h4 with ⟨mu, back3⟩, h11
        unbind h4 with ⟨i5, back4⟩, h12
        change core.slice.index.SliceIndexRangeUsizeSlice.index_mut _ _ = _ at h6
        unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at h6
        split at h6
        rotate_left
        · simp at h6
        next bounds =>
        have bounds : used.val ≤ i1.val ∧ i1.val ≤ room.val.length := by simpa using bounds
        cases same h6
        unfold core.mem.maybe_uninit.SliceMaybeUninit.write_copy_of_slice at h7
        split at h7
        rotate_left
        · simp at h7
        next len =>
        cases same h7
        unfold core.mem.maybe_uninit.MaybeUninit.write at h12
        cases same h12
        cases same h4
        unfold Slice.index_mut_usize at h11
        unbind h11 with old, h13
        cases same h11
        have at_ := (List.getElem?_eq_some_iff.mp (index_at h13)).1
        have wide : nm.val.length = nm.len.val := rfl
        have cap := room.property
        have capn := nm.property
        have a := sum (by first | exact .inl h5 | exact .inr h5)
        have b := sum (by first | exact .inl h8 | exact .inr h8)
        have c := sum (by first | exact .inl h9 | exact .inr h9)
        have e := diff (by first | exact .inl h10 | exact .inr h10)
        simp only [Slice.from_val, List.length_setSlice!] at at_
        have one : (1#usize : Std.Usize).val = 1 := rfl
        rw [one] at b e
        have i1_ : i1.val = used.val+nm.val.length := by omega
        have i4_ : i4.val = used.val+nm.val.length := by omega
        have used_ : used1.val = used.val+nm.val.length+1 := by omega
        refine ⟨by simp [used_, Nat.add_assoc], by omega, ?_⟩
        simp only [Slice.set, Slice.setAtNat, Slice.from_val]
        rw [i4_, used_, show nm.val.length = (nm.val.map some).length by simp, put _ _ _ _ (by simp; omega)]
        simp
    unbind hx with i5, h5
    unbind hx with i6, h6
    unbind hx with off, h7
    unbind hx with ⟨w, id⟩, h8
    simp only [uncurry_apply_pair] at hx
    unbind hx with i7, h9
    unbind hx with i8, h10
    unbind hx with u, h11
    cases same hx
    cases key.symm.trans (index_at h8)
    obtain ⟨len1, fits1, room1_⟩ := wrote
    dsimp only at run
    obtain ⟨len2, fits2, room2_, starts⟩ := ih (by omega) (by rw [room1_]; simp; omega) run
    have size1 : room1.val.length = room.val.length := by rw [room1_]; simp; omega
    rw [up] at len2 room2_ starts
    rw [part]
    have first_ := adds_cons line (show lo.val < lo.val+1 by omega)
    rw [← own_, adds_self _ (Nat.le_refl _), List.append_nil] at first_
    have later := fun j (h : lo.val < j) => adds_cons line (show lo.val < j+1 by omega)
    simp only [← own_] at later
    generalize (if own then nm.val ++ [0#u8] else []) = mine at *
    generalize adds (lines names sorted) (lo.val+1) hi.val = more at *
    refine ⟨by simp; omega, by omega, ?_, fun j a b => ?_⟩
    · have front : (room.val.take used.val ++ mine.map some).length = used1.val := by simp; omega
      rw [room2_, room1_, List.take_left' front, ← front, List.drop_append, List.drop_eq_nil_of_le (by omega), front,
        Nat.add_sub_cancel_left, List.drop_drop, List.nil_append]
      simp only [List.map_append, List.length_append, len1, List.append_assoc, Nat.add_assoc]
    · rcases Nat.eq_or_lt_of_le a with rfl | a
      · refine ⟨_, _, key, line, i7, i8, ?_, ?_, ?_⟩
        · show _ = id.val; rw [lifted h9]; scalar_tac
        · unfold bald_parallel_write.SharedInit.write at h11
          split at h11
          · next yes => exact yes
          · simp at h11
        · intro size small big
          have is : size = base.val+used1.val := by show _+(adds _ _ _).length = _; rw [first_]; omega
          have c := plus (by first | exact .inl h5 | exact .inr h5) (by omega)
          have one : (1#usize : Std.Usize).val = 1 := rfl
          have wide : nm.val.length = nm.len.val := rfl
          have d := minus (by first | exact .inl h6 | exact .inr h6) (by omega)
          have e := minus (by first | exact .inl h7 | exact .inr h7) (by omega)
          have : i8.val = off.val := by
            have := off.hBounds
            rw [lifted h10, UScalar.cast_val_eq, Nat.mod_eq_of_lt]
            rcases System.Platform.numBits_eq with w | w <;> simp [w] at this ⊢ <;> omega
          omega
      · obtain ⟨k', n, one, two, slot, o, three, four, five⟩ := starts j a b
        refine ⟨k', n, one, two, slot, o, three, four, ?_⟩
        intro size small big
        have same_ : size = base.val+used1.val+(adds (lines names sorted) (lo.val+1) (j+1)).length := by
          show _+(adds _ _ _).length = _
          rw [later j a, List.length_append]; omega
        rw [five (by omega) (by omega), same_]

#print axioms fill_ok

end EndShareWrite
