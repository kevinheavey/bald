import BaldElfRelr.Funs
import RelrScan

/-! Direct checks of the Rust window operations extracted by Aeneas.
The result includes every mutated argument, including the scan index. -/
open Aeneas Aeneas.Std Result bald_elf_relr

namespace Relr.Extracted

-- This proof is checked twice. The two extraction modes use different shift operators.
set_option maxRecDepth 4096 in
theorem bitmap (w c x m : Std.U64) (hw : w = 4#u64 ∨ w = 8#u64) :
    ∃ (accepted : Bool) (updated : Std.U64),
      window.Bitmap.insert (WORD := w) m c x = ok (accepted, updated) ∧
      (accepted, updated.val) = match rotateMark w.val c.val x.val with
        | none => (false, m.val)
        | some bit => (true, m.val ||| bit) := by
  have size : window.Bitmap.SLOTS w = ok ⟨BitVec.ofNat 64 (slots w.val)⟩ := by
    rcases hw with rfl | rfl
    · change window.Bitmap.SLOTS 4#u64 = ok 31#u64
      simp only [window.Bitmap.SLOTS, show 4#u64 * 8#u64 = ok 32#u64 by rfl, bind_ok,
        show 32#u64 - 1#u64 = ok 31#u64 by rfl]
    · change window.Bitmap.SLOTS 8#u64 = ok 63#u64
      simp only [window.Bitmap.SLOTS, show 8#u64 * 8#u64 = ok 64#u64 by rfl, bind_ok,
        show 64#u64 - 1#u64 = ok 63#u64 by rfl]
  have cap : slots w.val ≤ 63 := by rcases hw with rfl | rfl <;> decide
  have bits : (BitVec.ofNat 64 (slots w.val)).toNat = slots w.val :=
    Nat.mod_eq_of_lt (by omega)
  let k := if w.val = 4 then 2 else 3
  have count : core.num.U64.trailing_zeros w = ⟨BitVec.ofNat 32 k⟩ := by
    rcases hw with rfl | rfl <;> rfl
  let b := core.num.U64.rotate_right (core.num.U64.wrapping_sub x c) ⟨BitVec.ofNat 32 k⟩
  have eq : (BitVec.rotateRight (BitVec.ofNat 64 x.val - BitVec.ofNat 64 c.val) k).toNat =
      b.val := by
    have small : (BitVec.ofNat 32 k).toNat = k := by dsimp [k]; split <;> decide
    have hx : BitVec.ofNat 64 x.val = x.bv := by rw [UScalar.val, BitVec.ofNat_toNat]; rfl
    have hc : BitVec.ofNat 64 c.val = c.bv := by rw [UScalar.val, BitVec.ofNat_toNat]; rfl
    rw [hx, hc]
    exact congrArg (fun n => (BitVec.rotateRight (x.bv - c.bv) n).toNat) small.symm
  simp only [window.Bitmap.insert, window.EvenAddress.get, size, count, lift, bind_ok,
    rotateMark]
  rw [eq]
  split
  · rename_i h
    change (BitVec.ofNat 64 (slots w.val)).toNat ≤ b.val at h
    rw [bits] at h
    rw [ite_eq_right (Nat.not_lt.mpr h)]
    exact ⟨false, m, rfl, rfl⟩
  · rename_i h
    change ¬ (BitVec.ofNat 64 (slots w.val)).toNat ≤ b.val at h
    rw [bits] at h
    rw [ite_eq_left (Nat.lt_of_not_ge h)]
    let s := UScalar.cast .U32 b
    have sc : s.val = b.val := by
      rw [show s = UScalar.cast .U32 b by rfl, UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (show b.val < 2^32 by omega)
    have lt : b.val < 64 := by omega
    have small : 2^b.val < 2^64 := Nat.pow_lt_pow_of_lt (by decide) lt
    -- Both the checked shift and the release build's wrapping shift succeed here.
    refine ⟨true, m ||| Std.U64.wrapping_shl 1#u64 s, ?_, ?_⟩
    · have shift : (1#u64 <<< b : Result Std.U64) = ok (Std.U64.wrapping_shl 1#u64 s) := by
        change UScalar.shiftLeft 1#u64 b.val = _
        unfold UScalar.shiftLeft
        rw [ite_eq_left (show b.val < UScalarTy.U64.numBits from lt)]
        congr 1
        apply UScalar.eq_of_val_eq
        change _ = (Std.U64.wrapping_shl 1#u64 s).bv.toNat
        rw [Std.U64.wrapping_shl_bv_eq, sc, Nat.mod_eq_of_lt lt]
        rfl
      -- Only the checked extraction contains a fallible shift.
      dsimp only [s, b] at shift
      simp [*]
      rfl
    change (true, (m.bv ||| (Std.U64.wrapping_shl 1#u64 s).bv).toNat) = (true, m.val ||| 2^b.val)
    rw [BitVec.toNat_or, Std.U64.wrapping_shl_bv_eq, sc, Nat.mod_eq_of_lt lt]
    change (true, m.val ||| (1 <<< b.val) % 2^64) = _
    rw [Nat.one_shiftLeft, Nat.mod_eq_of_lt small]

private theorem miss {w c x : Std.U64} (hw : w = 4#u64 ∨ w = 8#u64)
    (m : Std.U64) (i : Std.Usize) (h : rotateMark w.val c.val x.val = none) :
    window.Window.insert (WORD := w) ⟨c, m⟩ x i = ok (false, ⟨c, m⟩, i) := by
  obtain ⟨a, m', run, post⟩ := bitmap w c x m hw
  simp only [h, Prod.mk.injEq] at post
  obtain ⟨rfl, hm⟩ := post
  have : m' = m := UScalar.eq_of_val_eq hm
  subst m'
  simp only [window.Window.insert, run, bind_ok]; rfl

private theorem hit {w c x : Std.U64} {bit : Nat} (hw : w = 4#u64 ∨ w = 8#u64)
    (m : Std.U64) (i : Std.Usize) (hi : i.val + 1 < UScalar.size .Usize)
    (h : rotateMark w.val c.val x.val = some bit) :
    ∃ (m' : Std.U64) (j : Std.Usize),
      window.Window.insert (WORD := w) ⟨c, m⟩ x i = ok (true, ⟨c, m'⟩, j) ∧
      m'.val = m.val ||| bit ∧ j.val = i.val + 1 := by
  obtain ⟨a, m', run, post⟩ := bitmap w c x m hw
  simp only [h, Prod.mk.injEq] at post
  obtain ⟨rfl, hm⟩ := post
  refine ⟨m', Std.Usize.wrapping_add i 1#usize, ?_, hm, ?_⟩
  · simp only [window.Window.insert, run, bind_ok]
    have inc : (i + 1#usize : Result Std.Usize) = ok (Std.Usize.wrapping_add i 1#usize) := by
      change UScalar.tryMk .Usize (i.val + (1#usize).val) = _
      have good : UScalar.check_bounds .Usize (i.val + (1#usize).val) := by
        apply (UScalar.check_bounds_eq_inBounds _ _).mpr
        rw [show (1#usize).val = 1 by simp]
        rw [UScalar.size_def] at hi
        exact hi
      unfold UScalar.tryMk UScalar.tryMkOpt
      rw [dite_eq_left good]
      change ok _ = _
      congr 1
      apply UScalar.eq_of_val_eq
      rw [UScalar.ofNatCore_val_eq, Std.Usize.wrapping_add_val_eq,
        show (1#usize).val = 1 by simp, Nat.mod_eq_of_lt hi]
    have pureInc : lift (Std.Usize.wrapping_add i 1#usize) = ok (Std.Usize.wrapping_add i 1#usize) := rfl
    simp [*]
  · rw [Std.Usize.wrapping_add_val_eq, show (1#usize).val = 1 by simp, Nat.mod_eq_of_lt hi]

/-- At each successive index the scanner returns the corresponding address
and a new scanner state. At the end it returns none. -/
def Reads {S : Type} (scan : window.Scan S) : List Std.U64 → Nat → S → Prop
  | [], n, s => ∀ i : Std.Usize, i.val = n → ∃ t, scan.read s i = ok (none, t)
  | x :: xs, n, s => ∀ i : Std.Usize, i.val = n →
      ∃ t, scan.read s i = ok (some x, t) ∧ Reads scan xs (n + 1) t

/-- The two reads in a loop iteration consume exactly the accepted prefix,
even when the first address fits and the second does not. -/
theorem fillPairs {S : Type} (scan : window.Scan S) (w c : Std.U64)
    (hw : w = 4#u64 ∨ w = 8#u64) (xs : List Std.U64)
    (s : S) (m : Std.U64) (i : Std.Usize)
    (reads : Reads scan xs i.val s) (room : i.val + xs.length < UScalar.size .Usize) :
    ∃ (out : Std.U64) (j : Std.Usize),
      window.Window.fill_from (WORD := w) scan ⟨c, m⟩ i s = ok (⟨c, out⟩, j) ∧
      pairScan (rotateMark w.val c.val) m.val (xs.map UScalar.val) =
        (out.val, (xs.map UScalar.val).drop (j.val - i.val)) ∧
      i.val ≤ j.val ∧ j.val ≤ i.val + xs.length := by
  match xs with
  | [] =>
    obtain ⟨t, eof⟩ := reads i rfl
    refine ⟨m, i, ?_, by simp [pairScan], le_rfl, by simp⟩
    unfold window.Window.fill_from window.Window.fill_from_loop
    rw [loop.eq_1]
    simp [window.Window.fill_from_loop.body, eof]
  | x :: xs =>
    obtain ⟨t, readX, tail⟩ := reads i rfl
    simp only [List.length_cons] at room
    cases hx : rotateMark w.val c.val x.val with
    | none =>
      refine ⟨m, i, ?_, ?_, le_rfl, by omega⟩
      · unfold window.Window.fill_from window.Window.fill_from_loop
        rw [loop.eq_1]
        simp [window.Window.fill_from_loop.body, readX, miss hw m i hx]
      · cases xs <;> simp [pairScan, hx]
    | some a =>
      obtain ⟨m₁, i₁, addX, mask₁, step₁⟩ := hit hw m i (by omega) hx
      cases xs with
      | nil =>
        obtain ⟨u, eof⟩ := tail i₁ step₁
        refine ⟨m₁, i₁, ?_, ?_, by omega, by simp; omega⟩
        · unfold window.Window.fill_from window.Window.fill_from_loop
          rw [loop.eq_1]
          simp [window.Window.fill_from_loop.body, readX, addX, eof]
        · simp [pairScan, hx, mask₁, step₁]
      | cons y ys =>
        obtain ⟨u, readY, rest⟩ := tail i₁ step₁
        simp only [List.length_cons] at room
        cases hy : rotateMark w.val c.val y.val with
        | none =>
          refine ⟨m₁, i₁, ?_, ?_, by omega, by simp; omega⟩
          · unfold window.Window.fill_from window.Window.fill_from_loop
            rw [loop.eq_1]
            simp [window.Window.fill_from_loop.body, readX, addX, readY, miss hw m₁ i₁ hy]
          · simp [pairScan, hx, hy, mask₁, step₁]
        | some b =>
          obtain ⟨m₂, i₂, addY, mask₂, step₂⟩ := hit hw m₁ i₁ (by omega) hy
          rw [← step₁, ← step₂] at rest
          obtain ⟨out, j, run, spec, lo, hi⟩ :=
            fillPairs scan w c hw ys u m₂ i₂ rest (by omega)
          refine ⟨out, j, ?_, ?_, by omega, by simp; omega⟩
          · unfold window.Window.fill_from window.Window.fill_from_loop at run ⊢
            rw [loop.eq_1]
            simp [window.Window.fill_from_loop.body, readX, addX, readY, addY]
            exact run
          · rw [mask₂, mask₁] at spec
            rw [show j.val - i.val = (j.val - i₂.val) + 1 + 1 by omega]
            simp only [List.map_cons, pairScan, hx, hy, List.drop_succ_cons]
            exact spec
termination_by xs

private abbrev sortedScan := sites.SortedSites.Insts.Bald_elf_relrWindowScan
private abbrev sortedInput := sites.SortedSites.Insts.Bald_elf_relrWindowInput

private theorem readAt (s : Slice Std.U64) (i : Std.Usize) :
    sortedScan.read s i = ok (s.val[i.val]?, s) := by
  simp [sites.SortedSites.Insts.Bald_elf_relrWindowScan.read,
    sites.SortedSites.addresses, core.slice.Slice.get,
    core.option.Option.copied]

theorem readsSuffix (s : Slice Std.U64) (n : Nat) (xs : List Std.U64)
    (h : s.val.drop n = xs) : Reads sortedScan xs n s := by
  induction xs generalizing n with
  | nil =>
    intro i hi
    refine ⟨s, ?_⟩
    rw [readAt, hi, ← List.head?_drop, h]
    rfl
  | cons x xs ih =>
    intro i hi
    refine ⟨s, ?_, ih (n + 1) ?_⟩
    · rw [readAt, hi, ← List.head?_drop, h]
      rfl
    · rw [← List.drop_drop, h, List.drop_succ_cons, List.drop_zero]

/-- For an actual slice, the Rust cursor advances by exactly the number of
consumed sites. The result preserves the cursor address and the input slice.
The mathematical cursor may already have wrapped in the Rust representation. -/
theorem fill (w c m : Std.U64) (s : Slice Std.U64) (i : Std.Usize)
    (hw : w = 4#u64 ∨ w = 8#u64) (hi : i.val ≤ s.val.length)
    (cursor : Nat) (hc : c.val = cursor % 2^64)
    (near : ∀ x ∈ s.val.drop i.val, cursor ≤ x.val + slots w.val * w.val) :
    let xs := (s.val.drop i.val).map UScalar.val
    let result := scanWindow w.val (slots w.val) cursor xs
    ∃ (out : Std.U64) (j : Std.Usize),
      window.Cursor.fill (WORD := w) sortedInput ⟨s, i⟩ ⟨c, m⟩ = ok (⟨s, j⟩, ⟨c, out⟩) ∧
      out.val = m.val ||| result.1 ∧
      (s.val.drop j.val).map UScalar.val = result.2 ∧
      i.val ≤ j.val ∧ j.val ≤ s.val.length := by
  have size : s.val.length < UScalar.size .Usize := by
    simpa using UScalar.hSize (Slice.len s)
  have room : i.val + (s.val.drop i.val).length = s.val.length := by
    rw [List.length_drop, Nat.add_sub_of_le hi]
  obtain ⟨out, j, run, spec, lo, hi'⟩ :=
    fillPairs sortedScan w c hw _ s m i (readsSuffix s i.val _ rfl) (by omega)
  have hp : ∀ x ∈ (s.val.drop i.val).map UScalar.val,
      rotateMark w.val c.val x = mark w.val (slots w.val) cursor x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    rw [hc]
    exact rotateMark_eq w.val (by rcases hw with rfl | rfl <;> decide)
      cursor a.val (UScalar.hmax a) (near a ha)
  rw [pairScan_eq _ _ _ _ _ _ hp, ← List.map_drop, List.drop_drop, Nat.add_sub_of_le lo] at spec
  refine ⟨out, j, ?_, (congrArg Prod.fst spec).symm, (congrArg Prod.snd spec).symm, lo, by omega⟩
  unfold window.Cursor.fill
  change (do let (win, next) ← window.Window.fill_from (WORD := w) sortedScan ⟨c, m⟩ i s
             ok (window.Cursor.mk s next, win)) = _
  simp [run]

/-- An empty mask emits nothing. Any other mask survives the conversion
to Rust's nonzero representation unchanged. -/
theorem pending (w m : Std.U64) :
    window.Bitmap.pending (WORD := w) m =
      ok (if h : m.val = 0 then none else some ⟨⟨m, h⟩⟩) := by
  simp only [window.Bitmap.pending, core.num.nonzero.NonZero.new,
    bind_ok]
  split <;> simp [core.option.Option.map,
    P.Insts.CoreOpsFunctionFnOnceTupleNonZeroU64NonZeroU64InnerPending.call_once, window.Pending.constructor]

/-- For the built-in u64 order, both the returned view and the caller's
slice contain the same sorted permutation, including duplicate sites. -/
theorem sort (s : Slice Std.U64) :
    sites.SortedSites.sort s ⦃ p =>
      p.1 = p.2 ∧ p.2.val.Perm s.val ∧
      p.2.val.Pairwise (fun a b => a.val ≤ b.val) ⦄ := by
  unfold sites.SortedSites.sort
  apply WP.spec_bind (core.slice.Slice.sort_unstable_u64.spec s)
  intro out post
  exact (WP.spec_ok _).mpr ⟨rfl, post⟩

#print axioms pending
#print axioms sort
#print axioms bitmap
#print axioms fillPairs
#print axioms fill
end Relr.Extracted
