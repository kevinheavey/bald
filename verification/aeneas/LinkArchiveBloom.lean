import ArchiveProbe.Funs
import LinkReadyBit

/-! Lazy archive lookup uses the upper 19 bits for the filter and
the low bits for routing. The filter below accumulates marks in
arbitrary order. Distinct names can set exactly the same bit. -/
open Aeneas Aeneas.Std Result ArchiveProbe
namespace LinkReference.Archive
set_option maxHeartbeats 3200000

def bit (h : Std.U64) := h.val / 2^45

theorem bit_lt (h : Std.U64) : bit h < 2^19 := by
  have bound : h.val < 2^64 := h.bv.isLt
  unfold bit
  omega

theorem slot (h : Std.U64) :
    ∃ i, LazyTable.impl.bloom_slot h = ok (i,Keys.flag (bit h%64)) ∧
      i.val = bit h/64 ∧ i.val < 8192 := by
  let top : Std.U64 := ⟨h.bv.ushiftRight 45⟩
  let n := UScalar.cast .Usize top
  let i : Std.Usize := ⟨n.bv.ushiftRight 6⟩
  have upper : h >>> 45#i32 = ok top ∧
      lift (Std.U64.wrapping_shr h (IScalar.hcast .U32 45#i32)) = ok top := by
    refine ⟨?_,rfl⟩
    change UScalar.shiftRight h 45 = _
    rw [UScalar.shiftRight,ite_eq_left (show 45 < UScalarTy.U64.numBits by decide)]
  have lower : n >>> 6#i32 = ok i ∧
      lift (Std.Usize.wrapping_shr n (IScalar.hcast .U32 6#i32)) = ok i := by
    have small : 6 < UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with b | b <;> simp [b]
    constructor
    · change UScalar.shiftRight n 6 = _
      rw [UScalar.shiftRight,ite_eq_left small]
    · apply congrArg ok
      apply (UScalar.eq_equiv_bv_eq _ _).mpr
      change n.bv.ushiftRight (6 % UScalarTy.Usize.numBits) = n.bv.ushiftRight 6
      rw [Nat.mod_eq_of_lt small]
  have bound := bit_lt h
  have eq : n.val = bit h := by
    have high : top.val = bit h := by
      change h.val >>> 45 = _
      rw [Nat.shiftRight_eq_div_pow]; rfl
    unfold n
    rw [UScalar.cast_val_eq,high,Nat.mod_eq_of_lt]
    rcases System.Platform.numBits_eq with b | b <;> simp only [UScalarTy.Usize_numBits_eq,b] <;> omega
  have idx : i.val = bit h / 64 := by
    change n.val >>> 6 = _
    rw [Nat.shiftRight_eq_div_pow,eq]
  have off : (n &&& 63#usize).val = bit h%64 := by
    rw [UScalar.val_and,eq]
    exact Nat.and_two_pow_sub_one_eq_mod _ 6
  have shift : 1#u64 <<< (n &&& 63#usize) = ok (Keys.flag (bit h%64)) := by
    change UScalar.shiftLeft 1#u64 (n &&& 63#usize).val = _
    rw [off,UScalar.shiftLeft,ite_eq_left (show bit h%64 < UScalarTy.U64.numBits from
      Nat.mod_lt _ (by decide))]
    rfl
  refine ⟨i,?_,idx,by omega⟩
  simp only [LazyTable.impl.bloom_slot,upper,bind_ok]
  rw [lift,bind_ok]
  dsimp only [n] at lower shift
  simp only [lower,bind_ok]
  rw [lift,bind_ok]
  simp only [Keys.bothShl shift,bind_ok]

def word (i : Nat) : List Std.U64 → Std.U64
  | [] => 0#u64
  | h :: hs =>
    let w := word i hs
    if bit h / 64 = i then w ||| Keys.flag (bit h % 64) else w

theorem marked (hs : List Std.U64) (h : Std.U64) :
    (word (bit h/64) hs).bv.getLsbD (bit h%64) = true ↔
      ∃ x ∈ hs, bit x = bit h := by
  induction hs with
  | nil => simp [word]
  | cons x xs ih =>
    rw [word]
    by_cases same : bit x/64 = bit h/64
    · rw [ite_eq_left same,Ready.set,ih]
      simp only [List.mem_cons]
      have eq : bit h % 64 = bit x % 64 ↔ bit x = bit h := by omega
      rw [eq]
      grind
    · rw [ite_eq_right same,ih]
      have ne : bit x ≠ bit h := by omega
      simp only [List.mem_cons]
      grind

def bloom (hs : List Std.U64) : alloc.vec.Vec Std.U64 :=
  .from ((List.range 8192).map fun i => word i hs) (by simp; scalar_tac)

theorem may_contain {t : LazyTable} {hs : List Std.U64} (built : t.bloom = bloom hs) (h : Std.U64) :
    ∃ b, LazyTable.impl.may_contain t h = ok b ∧ (b = true ↔ ∃ x ∈ hs, bit x = bit h) := by
  obtain ⟨i,pos,idx,lt⟩ := slot h
  have read : t.bloom.index_usize i = ok (word (bit h/64) hs) := by
    have hit : t.bloom.val[i.val]? = some (word (bit h/64) hs) := by
      rw [built,← idx]
      simp [bloom,lt]
    simp [alloc.vec.Vec.index_usize,hit]
  refine ⟨word (bit h/64) hs &&& Keys.flag (bit h%64) != 0#u64,?_,?_⟩
  · simp only [LazyTable.impl.may_contain,pos,bind_ok,alloc.vec.Vec.index_slice_index,lift]
    change (do let w ← t.bloom.index_usize i
               ok (w &&& Keys.flag (bit h%64) != 0#u64)) = _
    rw [read,bind_tc_ok]
  · simp only [bne_iff_ne,ne_eq,Ready.test,Bool.not_eq_false,marked]

end LinkReference.Archive
