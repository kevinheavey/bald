import RelrEncoderCommon

/-! Authenticated RELR uses checked distances and consumes one site at a
time. An address with another residue remains available as a literal. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr
namespace Relr.Extracted.Auth
open Encoder

theorem peek (s : Slice Std.U64) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice _) s i =
      ok (s.val.drop i.val).head? := by
  rw [List.head?_drop]
  simp [core.slice.Slice.get]

theorem skipBase (s : Slice Std.U64) (x : Std.U64) (i : Std.Usize)
    (hi : i.val ≤ s.val.length) (xs : List Std.U64) (h : s.val.drop i.val = xs) :
    ∃ j : Std.Usize, encode_auth_loop0_loop0 s i x = ok j ∧
      (s.val.drop j.val).map UScalar.val = skip x.val (xs.map UScalar.val) ∧
      i.val ≤ j.val ∧ j.val ≤ s.val.length := by
  unfold encode_auth_loop0_loop0
  rw [loop.eq_1]
  cases xs with
  | nil =>
    exact ⟨i, by simp [encode_auth_loop0_loop0.body, peek, h], by simp [h, skip], le_rfl, hi⟩
  | cons y ys =>
    have lt : i.val < s.val.length := by
      have := congrArg List.length h
      simp at this
      omega
    have size : s.val.length < UScalar.size .Usize := by simpa using UScalar.hSize (Slice.len s)
    have step : encode_auth_loop0_loop0.body s x i =
        ok (if x.val = y.val then cont (inc i) else done i) := by
      have checked := checkedInc i (by omega)
      have wrapped : lift (Std.Usize.wrapping_add i 1#usize) = ok (inc i) := rfl
      simp only [encode_auth_loop0_loop0.body, peek, h, List.head?_cons, bind_ok]
      simp [*, core.cmp.impls.PartialEqShared.eq, core.cmp.impls.PartialEqU64.eq, liftFun2, inc]
      split <;> split <;> first | rfl | scalar_tac
    simp only [step, bind_ok, List.map_cons, skip]
    by_cases he : x.val = y.val <;> simp only [he, ↓reduceIte]
    · have e := incVal s i lt
      have tail : s.val.drop (inc i).val = ys := by
        rw [e, ← List.drop_drop, h, List.drop_succ_cons, List.drop_zero]
      obtain ⟨j, run, spec, lo, high⟩ := skipBase s x (inc i) (by omega) ys tail
      exact ⟨j, run, by rw [← he]; exact spec, by omega, high⟩
    · exact ⟨i, rfl, by simp [h], le_rfl, hi⟩
termination_by xs.length
decreasing_by simp_all only [List.length_cons]; omega

private theorem bit (q : Std.U64) (lt : q.val < 63) :
    let b := Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 q)
    (1#u64 <<< q : Result Std.U64) = ok b ∧ b.val = 2^q.val := by
  let k := UScalar.cast .U32 q
  have cast : k.val = q.val := by
    rw [show k = UScalar.cast .U32 q from rfl, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (show q.val < 2^32 by omega)
  have small : q.val < 64 := by omega
  constructor
  · change UScalar.shiftLeft 1#u64 q.val = _
    unfold UScalar.shiftLeft
    rw [ite_eq_left (show q.val < UScalarTy.U64.numBits from small)]
    congr 1
    apply UScalar.eq_of_val_eq
    change _ = (Std.U64.wrapping_shl 1#u64 k).bv.toNat
    rw [Std.U64.wrapping_shl_bv_eq, cast, Nat.mod_eq_of_lt small]
    rfl
  · change (Std.U64.wrapping_shl 1#u64 k).bv.toNat = _
    rw [Std.U64.wrapping_shl_bv_eq, cast, Nat.mod_eq_of_lt small]
    change (1 <<< q.val) % 2^64 = _
    rw [Nat.one_shiftLeft, Nat.mod_eq_of_lt (Nat.pow_lt_pow_of_lt (by decide) small)]

theorem accept (s : Slice Std.U64) (c : Std.U64) (i : Std.Usize) (m x : Std.U64)
    (get : (s.val.drop i.val).head? = some x) (lt : i.val < s.val.length) :
    match mark 8 63 c.val x.val with
    | none => encode_auth_loop0_loop1_loop0.body s c i m = ok (done (i, m))
    | some b => ∃ n : Std.U64, n.val = m.val ||| b ∧
        encode_auth_loop0_loop1_loop0.body s c i m = ok (cont (inc i, n)) := by
  have sub := Std.U64.checked_sub_bv_spec x c
  cases h : Std.U64.checked_sub x c with
  | none =>
    rw [h] at sub
    have small : x.val < c.val := sub
    simp [encode_auth_loop0_loop1_loop0.body, peek, get, lift, h, mark, Nat.not_le.mpr small]
  | some d =>
    rw [h] at sub
    obtain ⟨le, val, _⟩ := sub
    have span : (63#u64 * 8#u64 : Result Std.U64) = ok 504#u64 := rfl
    have span' : Std.U64.wrapping_mul 63#u64 8#u64 = 504#u64 := rfl
    have hit : mark 8 63 c.val x.val =
        if d.val ≥ 504 then none else
        if d.val % 8 = 0 then some (2 ^ (d.val / 8)) else none := by
      simp only [mark, le, true_and, ← val]
      split <;> split <;> simp_all <;> omega
    rw [hit]
    clear le val
    by_cases far : d.val ≥ 504
    · simp [*, encode_auth_loop0_loop1_loop0.body, peek, lift]
    by_cases aligned : d.val % 8 = 0
    · obtain ⟨q, div, quotient⟩ := UScalar.div_spec d (y := 8#u64) (by decide)
      change q.val = d.val / 8 at quotient
      obtain ⟨shift, value⟩ := bit q (by omega)
      have size : s.val.length < UScalar.size .Usize := by simpa using UScalar.hSize (Slice.len s)
      have checked := checkedInc i (by omega)
      rw [ite_eq_right far, ite_eq_left aligned]
      refine ⟨m ||| Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 q), ?_, ?_⟩
      · change (m.bv ||| _).toNat = _
        rw [BitVec.toNat_or]
        exact congrArg (m.val ||| ·) (value.trans (by rw [quotient]))
      · simp [*, encode_auth_loop0_loop1_loop0.body, peek, lift,
          core.num.U64.is_multiple_of, UScalar.is_multiple_of, inc]
    · simp [*, encode_auth_loop0_loop1_loop0.body, peek, lift,
        core.num.U64.is_multiple_of, UScalar.is_multiple_of]

/-- The authenticated scan visits one site per step. It uses the same
bitmap and returns the same suffix as the paired scan in the codec. -/
theorem fill (s : Slice Std.U64) (c : Std.U64) (i : Std.Usize) (m : Std.U64)
    (hi : i.val ≤ s.val.length) (xs : List Std.U64) (h : s.val.drop i.val = xs) :
    ∃ (n : Std.U64) (j : Std.Usize), encode_auth_loop0_loop1_loop0 i s c m = ok (j, n) ∧
      pairScan (mark 8 63 c.val) m.val (xs.map UScalar.val) =
        (n.val, (s.val.drop j.val).map UScalar.val) ∧
      i.val ≤ j.val ∧ j.val ≤ s.val.length := by
  unfold encode_auth_loop0_loop1_loop0
  rw [loop.eq_1]
  cases xs with
  | nil =>
    exact ⟨m, i, by simp [encode_auth_loop0_loop1_loop0.body, peek, h],
      by simp [pairScan, h], le_rfl, hi⟩
  | cons x xs =>
    have lt : i.val < s.val.length := by
      have := congrArg List.length h
      simp at this
      omega
    have step := accept s c i m x (by simp [h]) lt
    rw [List.map_cons, pairScan_eq 8 63 c.val _ _ _ (by intros; rfl), scanWindow]
    cases hb : mark 8 63 c.val x.val with
    | none =>
      rw [hb] at step
      exact ⟨m, i, by simp [step], by simp [h], le_rfl, hi⟩
    | some b =>
      rw [hb] at step
      obtain ⟨n, val, run⟩ := step
      have e := incVal s i lt
      have tail : s.val.drop (inc i).val = xs := by
        rw [e, ← List.drop_drop, h, List.drop_succ_cons, List.drop_zero]
      obtain ⟨p, j, next, spec, lo, high⟩ := fill s c (inc i) n (by omega) xs tail
      rw [pairScan_eq 8 63 c.val _ _ _ (by intros; rfl), val, Nat.or_assoc] at spec
      exact ⟨p, j, by simp only [run, bind_ok]; exact next, spec, by omega, high⟩
termination_by xs.length
decreasing_by simp_all only [List.length_cons]; omega

theorem bits (c : Nat) : PicksBits (mark 8 63 c) := by
  intro x b h
  unfold mark at h
  split at h
  · rename_i good
    cases h
    exact ⟨_, good.2.2, rfl⟩
  · contradiction

#print axioms accept
#print axioms fill
end Relr.Extracted.Auth
