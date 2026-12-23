import Straight

/-! Read little-endian fields and compare opcodes in a short sequence of
instruction bytes. Values are plain integers, so each decoder's theorem
can state its displacement without Rust's integer types. -/
open Aeneas Aeneas.Std Result
namespace Stub

/-- The unsigned value of little-endian bytes. -/
def unsigned : List Std.U8 → Nat
  | [] => 0
  | b :: rest => b.val + 256 * unsigned rest

/-- The two's complement value of four little-endian bytes. -/
def signed (l : List Std.U8) : Int :=
  if unsigned l < 2147483648 then unsigned l else unsigned l - 4294967296

theorem little (l : List Std.U8) : (BitVec.fromLEBytes (l.map Std.U8.bv)).toNat = unsigned l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have small : x.bv.toNat < 2 ^ 8 := x.bv.isLt
    rw [List.map_cons,BitVec.fromLEBytes, BitVec.toNat_or, unsigned,
      BitVec.toNat_setWidth_of_le (by simp), BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth_of_le (by simp), Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    · rw [ih, Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt small, Nat.add_comm]
      rfl
    · rw [List.length_cons, Nat.mul_succ 8 _, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right (BitVec.fromLEBytes _).isLt (by decide)

private theorem natCast {m n : Nat} (h : m = n) (x : BitVec m) : (x.cast h).toNat = x.toNat := by
  subst n; rfl

theorem word16 (a : Std.Array Std.U8 2#usize) :
    (core.num.U16.from_le_bytes a).val = unsigned a.val := by
  change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 16).toNat = _
  rw [natCast,little]

theorem word32 (a : Std.Array Std.U8 4#usize) :
    (core.num.U32.from_le_bytes a).val = unsigned a.val := by
  change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 32).toNat = _
  rw [natCast,little]

theorem word64 (a : Std.Array Std.U8 8#usize) :
    (core.num.U64.from_le_bytes a).val = unsigned a.val := by
  change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 64).toNat = _
  rw [natCast,little]

theorem offset32 (a : Std.Array Std.U8 4#usize) :
    (core.num.I32.from_le_bytes a).val = signed a.val := by
  change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 32).toInt = _
  rw [BitVec.toInt_eq_toNat_cond,natCast,little,signed]
  split_ifs <;> omega

theorem tail (s : Slice Std.U8) (k : Std.Usize) (le : k.val ≤ s.val.length) :
    ∃ r, core.slice.index.SliceIndexRangeFromUsizeSlice.index {start := k} s = ok r ∧
      r.val = s.val.drop k.val := by
  refine ⟨s.drop k,?_,by simp⟩
  simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.index,Slice.length,le,ite_true]

theorem head (s : Slice Std.U8) (k : Std.Usize) (le : k.val ≤ s.val.length) :
    ∃ r, core.slice.index.SliceIndexRangeToUsizeSlice.index {«end» := k} s = ok r ∧
      r.val = s.val.take k.val := by
  refine ⟨.from (s.val.slice 0 k.val) (by scalar_tac),?_,by simp [List.slice]⟩
  have le' : k ≤ s.length := le
  simp only [core.slice.index.SliceIndexRangeToUsizeSlice.index,le',ite_true]

theorem middle (s : Slice Std.U8) (j k : Std.Usize) (order : j.val ≤ k.val)
    (le : k.val ≤ s.val.length) :
    ∃ r, core.slice.index.SliceIndexRangeUsizeSlice.index {start := j, «end» := k} s = ok r ∧
      r.val = (s.val.drop j.val).take (k.val - j.val) := by
  refine ⟨.from (s.val.slice j.val k.val) (by scalar_tac),?_,by simp [List.slice]⟩
  have le' : j ≤ k ∧ k ≤ s.length := ⟨order,le⟩
  simp only [core.slice.index.SliceIndexRangeUsizeSlice.index,le',and_self,ite_true]

/-- A slice of the right length becomes an array. -/
theorem array {n : Std.Usize} (s : Slice Std.U8) (h : s.val.length = n.val) :
    ∃ a : Std.Array Std.U8 n,
      core.array.TryFromArrayCopySlice.try_from n core.marker.CopyU8 s = ok (.Ok a) ∧
      a.val = s.val := by
  have h' : s.length = n := h
  refine ⟨.from s.val (by simp [h]),?_,by simp⟩
  unfold core.array.TryFromArrayCopySlice.try_from
  exact dite_eq_left h'

theorem four (s : Slice Std.U8) (h : s.val.length = 4) :
    ∃ a : Std.Array Std.U8 4#usize,
      core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s = ok (.Ok a) ∧
      a.val = s.val := array s h

private theorem pairs (xs ys : List Std.U8) (h : xs.length = ys.length) :
    List.allM (fun (x, y) => core.cmp.PartialEqU8.eq x y) (xs.zip ys) =
      ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [pure]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp at h
      by_cases same : x = y <;> simp [same,ih ys h,pure]

theorem equal {n : Std.Usize} (s : Slice Std.U8) (a : Std.Array Std.U8 n) :
    core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a = ok (decide (s.val = a.val)) := by
  unfold core.array.equality.SliceArray.eq
  split
  · exact pairs _ _ (by assumption)
  · rename_i h
    simp [show s.val ≠ a.val from fun e => h (congrArg List.length e)]

theorem differ {n : Std.Usize} (s : Slice Std.U8) (a : Std.Array Std.U8 n) :
    core.array.equality.SliceArray.ne core.cmp.PartialEqU8 s a = ok (decide (s.val ≠ a.val)) := by
  simp [core.array.equality.SliceArray.ne,equal]

/-- `checked_add_signed` succeeds exactly when the integer sum fits. -/
theorem reaches (x z : Std.U64) (d : Std.I64) :
    Std.U64.checked_add_signed x d = some z ↔ (x.val : Int) + d.val = z.val := by
  have spec := UScalar.checked_add_signed_spec x d
  dsimp only at spec
  have valid : z.val ≤ Std.U64.max := by scalar_tac
  have bound := UScalar.max_UScalarTy_U64_eq
  rw [Std.U64.checked_add_signed]
  cases h : UScalar.checked_add_signed x d with
  | none => rw [h] at spec; simp; omega
  | some y =>
    rw [h] at spec
    rw [Option.some.injEq]
    constructor
    · rintro rfl; exact spec.2.2.symm
    · intro e; exact UScalar.eq_of_val_eq (by omega)

/-- `wrapping_add_signed` keeps the sum modulo the address space. -/
theorem wraps (x : Std.U64) (d : Std.I64) :
    ((Std.U64.wrapping_add_signed x d).val : Int) = ((x.val : Int) + d.val) % 2 ^ 64 := by
  have h := UScalar.wrapping_add_signed_val_eq x d
  have size : UScalar.size .U64 = 2 ^ 64 := by simp [UScalar.size_def]
  change ((UScalar.wrapping_add_signed x d).val : Int) = _
  rw [h,size]
  omega

/-- `checked_add` fails exactly when the sum leaves the address space. -/
theorem add (x y : Std.U64) :
    (Std.U64.checked_add x y = none ∧ Std.U64.max < x.val + y.val) ∨
    ∃ z, Std.U64.checked_add x y = some z ∧ z.val = x.val + y.val ∧ x.val + y.val ≤ Std.U64.max := by
  have h := Std.U64.checked_add_bv_spec x y
  cases e : Std.U64.checked_add x y with
  | none => rw [e] at h; exact .inl ⟨rfl,h⟩
  | some z =>
    rw [e] at h
    have := z.hBounds
    exact .inr ⟨z,rfl,h.2.1,h.1⟩

/-- The first four bytes, copied into an array. -/
theorem loads (s : Slice Std.U8) (h : 4 ≤ s.val.length) :
    ∃ (r : Slice Std.U8) (a : Std.Array Std.U8 4#usize), core.slice.index.SliceIndexRangeToUsizeSlice.index {«end» := 4#usize} s = ok r ∧
      core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 r = ok (.Ok a) ∧
      a.val = s.val.take 4 := by
  obtain ⟨r,run,bytes⟩ := head s 4#usize h
  have bytes' : r.val = s.val.take 4 := bytes
  obtain ⟨a,copy,same⟩ := four r (by rw [bytes',List.length_take]; omega)
  exact ⟨r,a,run,copy,same.trans bytes'⟩

/-- The `n` bytes at offset `start`. -/
def field (l : List Std.U8) (start n : Nat) : List Std.U8 := (l.drop start).take n

theorem single (l : List Std.U8) (k : Nat) (h : k < l.length) : field l k 1 = [l[k]] := by
  simp [field,List.take_one,List.head?_drop,h]

theorem at_byte {n : Std.Usize} (a : Std.Array Std.U8 n) (k : Std.Usize) (h : k.val < n.val) :
    ∃ b, Array.index_usize a k = ok b ∧ field a.val k.val 1 = [b] := by
  have h' : k.val < a.val.length := by simp [h]
  exact ⟨a.val[k.val],by simp [Array.index_usize,h],single _ _ h'⟩

theorem byte_eq (a b : Std.U8) : [a] = [b] ↔ a = b := by simp

end Stub
