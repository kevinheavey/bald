import Kernels
open Aeneas Aeneas.Std Result ControlFlow Error
open Aeneas.Std.core.core_arch.Simd Aeneas.Std.FearlessSimd kernels
set_option maxHeartbeats 1200000
namespace Scan

/-- The sentinel when no NUL occurs is the slice length. -/
def first (s : Slice Std.U8) := s.val.findIdx (· == 0#u8)

theorem bound (s : Slice Std.U8) : first s ≤ s.val.length := List.findIdx_le_length

theorem hit (s : Slice Std.U8) (h : first s < s.val.length) : s.val[first s] = 0#u8 :=
  beq_iff_eq.mp ((List.findIdx_eq (p := (· == 0#u8)) h).mp rfl).1

theorem miss (s : Slice Std.U8) {i : Nat} (h : i < first s) :
    s.val[i]'(Nat.lt_of_lt_of_le h (bound s)) ≠ 0#u8 := by
  simpa using List.not_of_lt_findIdx (p := (· == 0#u8)) (xs := s.val) h

theorem plus (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c, a + b = ok c ∧ c.val = a.val + b.val := by
  change ∃ c, UScalar.tryMk .Usize _ = ok c ∧ _
  unfold UScalar.tryMk UScalar.tryMkOpt
  split
  · exact ⟨_, rfl, by simp⟩
  · rename_i hn
    simp at hn
    scalar_tac

def Correct (s : Slice Std.U8) (r : Result Std.Usize) :=
  ∃ n, r = ok n ∧ n.val = first s

theorem scalar (s : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ first s) :
    Correct s (nul_len_simd_Avx2_loop0_loop0 s i) := by
  have hb := bound s
  unfold nul_len_simd_Avx2_loop0_loop0
  rw [loop.eq_def]
  simp only [nul_len_simd_Avx2_loop0_loop0.body, UScalar.lt_equiv, Slice.len]
  by_cases h : i.val < s.val.length
  · simp [h, Slice.index_usize]
    by_cases he : i.val = first s
    · have hz : s.val[i.val] = 0#u8 := by simp [he, hit s (by omega)]
      simp [hz, Correct]; exact he
    · have hn := miss s (show i.val < first s by omega)
      obtain ⟨j, hj, hv⟩ := plus i 1#usize (by have := s.property; scalar_tac)
      simp [hn, hj]
      exact scalar s j (by simp at hv; omega)
  · simp [h, Correct]
    omega
termination_by first s - i.val
decreasing_by simp at hv; omega

theorem lane {n : Nat} (v : Fin n → Bool) (i : Nat) (h : i < 64) :
    (bitmask v).bv.getLsbD i = if hi : i < n then v ⟨i, hi⟩ else false := by
  unfold bitmask
  change (pack (n := 64) 1 (fun j => if h : j < n then BitVec.ofBool (v ⟨j,h⟩) else 0)).getLsbD i = _
  conv => lhs; arg 2; rw [← Nat.mul_one i, ← Nat.add_zero (i * 1)]
  rw [getLsbD_pack _ i 0 h (by decide)]
  split <;> simp

def offset (m : Std.U64) : Std.Usize := UScalar.cast .Usize (core.num.U64.trailing_zeros m)

theorem ctz (m : Std.U64) (hm : m ≠ 0#u64) :
    (offset m).val = m.bv.ctz.toNat ∧ m.bv.ctz.toNat < 64 := by
  have ne : m.bv ≠ 0#64 := fun h => hm (UScalar.eq_of_val_eq (by simp [UScalar.val, h]))
  have small : m.bv.ctz.toNat < 64 := BitVec.ctz_lt_iff_ne_zero.mpr ne
  refine ⟨?_, small⟩
  unfold offset
  rw [UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by
    change 32 ≤ System.Platform.numBits
    have := System.Platform.numBits_eq
    omega)]
  change (m.bv.ctz.setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

/-- The loop invariant is that we have not advanced past the first matching byte.
A zero mask preserves it. Otherwise ctz determines the exact answer. -/
theorem locateBy {n : Nat} (p : Std.U8 → Bool) (s : Slice Std.U8) (i : Nat)
    (hi : i ≤ s.val.findIdx p) (he : i + n ≤ s.val.length) (hw : n ≤ 64)
    (v : Fin n → Bool)
    (hv : ∀ j, v j = true ↔ p (s.val[i+j.val]'(by omega)) = true) :
    (bitmask v = 0#u64 ∧ i + n ≤ s.val.findIdx p) ∨
    (bitmask v ≠ 0#u64 ∧ i + (offset (bitmask v)).val = s.val.findIdx p) := by
  have hitP (h : s.val.findIdx p < s.val.length) : p s.val[s.val.findIdx p] = true :=
    ((List.findIdx_eq (p := p) h).mp rfl).1
  by_cases hm : bitmask v = 0#u64
  · left
    refine ⟨hm, ?_⟩
    by_contra! h
    let j : Fin n := ⟨s.val.findIdx p - i, by omega⟩
    have hj : i + j.val = s.val.findIdx p := by dsimp [j]; omega
    have hx := (hv j).mpr (by simp [hj, hitP (by omega)])
    have hz := lane v j.val (by omega)
    rw [hm, dite_eq_left j.isLt] at hz
    simp [hx] at hz
  right
  obtain ⟨hoff, ht⟩ := ctz _ hm
  refine ⟨hm, ?_⟩
  rw [hoff]
  have ne : (bitmask v).bv ≠ 0#64 :=
    fun h => hm (UScalar.eq_of_val_eq (by simp [UScalar.val, h]))
  have t := BitVec.getLsbD_true_ctz_of_ne_zero ne
  rw [lane v _ ht] at t
  split at t
  · rename_i h
    have hz := (hv ⟨_, h⟩).mp t
    apply Nat.le_antisymm
    · by_contra! hlt
      let j : Fin n := ⟨s.val.findIdx p - i, by omega⟩
      have hj : i + j.val = s.val.findIdx p := by dsimp [j]; omega
      have hx := (hv j).mpr (by simp [hj, hitP (by omega)])
      have hb := BitVec.getLsbD_false_of_lt_ctz (x := (bitmask v).bv)
        (show j.val < (bitmask v).bv.ctz.toNat by omega)
      rw [lane v _ (by omega), dite_eq_left j.isLt] at hb
      exact Bool.noConfusion (hx.symm.trans hb)
    · apply Nat.le_of_not_gt
      intro lt
      have missP := List.not_of_lt_findIdx lt
      exact Bool.noConfusion (hz.symm.trans missP)
  · contradiction

theorem locate {n : Nat} (s : Slice Std.U8) (i : Nat)
    (hi : i ≤ first s) (he : i + n ≤ s.val.length) (hw : n ≤ 64)
    (v : Fin n → Bool)
    (hv : ∀ j, v j = true ↔ s.val[i+j.val]'(by omega) = 0#u8) :
    (bitmask v = 0#u64 ∧ i + n ≤ first s) ∨
    (bitmask v ≠ 0#u64 ∧ i + (offset (bitmask v)).val = first s) := by
  apply locateBy (· == 0#u8) s i hi he hw v
  simpa using hv

def part (s : Slice Std.U8) (i e : Std.Usize) :=
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
    s { start := i, «end» := e }

theorem sub (s : Slice Std.U8) (i e : Std.Usize)
    (hi : i.val ≤ e.val) (he : e.val ≤ s.val.length) :
    ∃ t, part s i e = ok t ∧ t.val = s.val.slice i.val e.val := by
  simp [part, core.slice.index.SliceIndexRangeUsizeSlice.index, UScalar.le_equiv,
    Slice.length, hi, he]

def Found (s : Slice Std.U8) (i e : Std.Usize) (mask : Std.U64) :=
  (mask = 0#u64 ∧ e.val ≤ first s) ∨ (mask ≠ 0#u64 ∧ i.val + (offset mask).val = first s)

theorem read16 (s : Slice Std.U8) (i e : Std.Usize)
    (hi : i.val ≤ first s) (hw : e.val = i.val + 16) (he : e.val ≤ s.val.length) :
    ∃ t v, part s i e = ok t ∧ bytes16 () t = ok v ∧ Found s i e (bits16 (eq16 v 0#u8)) := by
  obtain ⟨t, ht, ht'⟩ := sub s i e (by omega) he
  have hl : t.val.length = 16 := by rw [ht', List.slice_length]; omega
  refine ⟨t, fun j => (t.val[j.val]'(by rw [hl]; exact j.isLt)).bv, ht, ?_, ?_⟩
  · unfold bytes16
    rw [dite_eq_left hl]
  · unfold Found
    rw [hw]
    apply locate s i.val hi (by omega) (by decide)
    intro j
    simp [eq16, ht', List.getElem_slice i.val e.val j.val s.val (by omega)]
    constructor
    · intro h; exact UScalar.eq_of_val_eq (congrArg BitVec.toNat h)
    · intro h; simp [h]

theorem sse (s : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ first s)
    (hs : s.val.length + 16 ≤ Usize.max) : Correct s (nul_len_simd_Sse2_loop0 () s i) := by
  have hb := bound s
  obtain ⟨e, he, hw⟩ := plus i 16#usize (by scalar_tac)
  simp at hw
  unfold nul_len_simd_Sse2_loop0
  rw [loop.eq_def, nul_len_simd_Sse2_loop0.body, he]
  by_cases h : e.val ≤ s.val.length
  · obtain ⟨t, v, ht, hv, hm⟩ := read16 s i e hi hw h
    unfold part at ht
    have hc : e ≤ s.len := by simpa [UScalar.le_equiv] using h
    simp only [bind_ok, ite_eq_left hc, ht, hv, lift, bne_iff_ne]
    rcases hm with ⟨hz, hn⟩ | ⟨hz, hn⟩
    · simp only [hz, ne_eq, not_true_eq_false, ite_false, bind_ok]
      have hd : first s - e.val < first s - i.val := by omega
      exact sse s e hn hs
    · obtain ⟨j, hj, hjv⟩ := plus i (offset _) (by rw [hn]; omega)
      unfold offset at hj
      simp only [ite_eq_left hz, hj, bind_ok]
      refine ⟨j, rfl, ?_⟩
      exact hjv.trans hn
  · obtain ⟨j, hj, hjv⟩ := scalar s i hi
    have ht : nul_len_simd_Sse2_loop0_loop2 s i = ok j := hj
    simp [h, ht, Correct, hjv]
termination_by first s - i.val
decreasing_by exact hd

theorem read32 (s : Slice Std.U8) (i e : Std.Usize)
    (hi : i.val ≤ first s) (hw : e.val = i.val + 32) (he : e.val ≤ s.val.length) :
    ∃ t v, part s i e = ok t ∧ bytes32 () t = ok v ∧ Found s i e (bits32 (eq32 v 0#u8)) := by
  obtain ⟨t, ht, ht'⟩ := sub s i e (by omega) he
  have hl : t.val.length = 32 := by rw [ht', List.slice_length]; omega
  refine ⟨t, fun j => (t.val[j.val]'(by rw [hl]; exact j.isLt)).bv, ht, ?_, ?_⟩
  · unfold bytes32
    rw [dite_eq_left hl]
  · unfold Found
    rw [hw]
    apply locate s i.val hi (by omega) (by decide)
    intro j
    simp [eq32, ht', List.getElem_slice i.val e.val j.val s.val (by omega)]
    constructor
    · intro h; exact UScalar.eq_of_val_eq (congrArg BitVec.toNat h)
    · intro h; simp [h]

theorem avx (s : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ first s)
    (hs : s.val.length + 32 ≤ Usize.max) : Correct s (nul_len_simd_Avx2_loop0 () s i) := by
  have hb := bound s
  obtain ⟨e, he, hw⟩ := plus i 32#usize (by scalar_tac)
  simp at hw
  unfold nul_len_simd_Avx2_loop0
  rw [loop.eq_def, nul_len_simd_Avx2_loop0.body, he]
  by_cases h : e.val ≤ s.val.length
  · obtain ⟨t, v, ht, hv, hm⟩ := read32 s i e hi hw h
    unfold part at ht
    have hc : e ≤ s.len := by simpa [UScalar.le_equiv] using h
    simp only [bind_ok, ite_eq_left hc, ht, hv, lift, bne_iff_ne]
    rcases hm with ⟨hz, hn⟩ | ⟨hz, hn⟩
    · simp only [hz, ne_eq, not_true_eq_false, ite_false, bind_ok]
      have hd : first s - e.val < first s - i.val := by omega
      exact avx s e hn hs
    · obtain ⟨j, hj, hjv⟩ := plus i (offset _) (by rw [hn]; omega)
      unfold offset at hj
      simp only [ite_eq_left hz, hj, bind_ok]
      refine ⟨j, rfl, ?_⟩
      exact hjv.trans hn
  · obtain ⟨k, hk, hkv⟩ := plus i 16#usize (by scalar_tac)
    simp at hkv
    have hc : ¬ e ≤ s.len := by simpa [UScalar.le_equiv] using h
    simp only [bind_ok, ite_eq_right hc, ite_true, hk]
    by_cases h16 : k.val ≤ s.val.length
    · obtain ⟨t, v, ht, hv, hm⟩ := read16 s i k hi hkv h16
      unfold part at ht
      have hk' : k ≤ s.len := by simpa [UScalar.le_equiv] using h16
      simp only [bind_ok, ite_eq_left hk', ht, hv, lift, bne_iff_ne]
      rcases hm with ⟨hz, hn⟩ | ⟨hz, hn⟩
      · obtain ⟨j, hj, hjv⟩ := scalar s k hn
        simp only [hz, ne_eq, not_true_eq_false, ite_false, bind_ok, hj]
        exact ⟨j, rfl, hjv⟩
      · obtain ⟨j, hj, hjv⟩ := plus i (offset _) (by rw [hn]; omega)
        unfold offset at hj
        simp only [ite_eq_left hz, hj, bind_ok]
        exact ⟨j, rfl, hjv.trans hn⟩
    · obtain ⟨j, hj, hjv⟩ := scalar s i hi
      have ht : nul_len_simd_Avx2_loop0_loop1 s i = ok j := hj
      simp [h16, ht, Correct, hjv]
termination_by first s - i.val
decreasing_by exact hd

/-- Rust requires the size of a slice in bytes to fit in isize.
This also ensures that the lookahead additions fit in usize. -/
theorem scanners (s : Slice Std.U8) (hs : s.val.length ≤ Isize.max.toNat) :
    Correct s (nul_len_sse2 s) ∧ Correct s (nul_len_avx2 s) := by
  have room : s.val.length + 32 ≤ Usize.max := by
    simp [Isize.max, Isize.numBits] at hs
    simp [Usize.max, Usize.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] at hs ⊢ <;> omega
  exact ⟨sse s 0#usize (by simp) (by omega), avx s 0#usize (by simp) room⟩

#print axioms scanners
end Scan
