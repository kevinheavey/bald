import StubBytes

/-! Byte strings in the order of dictionaries, and as the words that hold eight of their bytes. For names that are compared from their
last byte back. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace TailOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Bytes := List Std.U8

/-- Order byte strings as dictionaries do. -/
def lex : Bytes → Bytes → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => (Ord.compare x.val y.val).then (lex xs ys)

/-- The first `n` bytes, filled up with NUL. -/
def pad : Nat → Bytes → Bytes
  | 0, _ => []
  | n + 1, [] => 0#u8 :: pad n []
  | n + 1, x :: xs => x :: pad n xs

theorem pad_length (n : Nat) (l : Bytes) : (pad n l).length = n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => cases l <;> simp [pad,ih]

theorem pad_nil (n : Nat) : pad n [] = List.replicate n 0#u8 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pad,ih,List.replicate_succ]

theorem pad_eq (n : Nat) (l : Bytes) : pad n l = l.take n ++ List.replicate (n - l.length) 0#u8 := by
  induction n generalizing l with
  | zero => simp [pad]
  | succ n ih => cases l <;> simp [pad,ih,pad_nil,List.replicate_succ]

/-- No name holds NUL. -/
def Name (l : Bytes) : Prop := ∀ x ∈ l, x.val ≠ 0

theorem before (y : Std.U8) (h : y.val ≠ 0) : Ord.compare 0 y.val = .lt := by
  rw [Nat.compare_eq_lt]; omega

theorem after (y : Std.U8) (h : y.val ≠ 0) : Ord.compare y.val 0 = .gt := by
  rw [Nat.compare_eq_gt]; omega

theorem same (n : Nat) : Ord.compare n n = .eq := Nat.compare_eq_eq.mpr rfl

theorem shift (c a b : Nat) : Ord.compare (c + a) (c + b) = Ord.compare a b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr (by omega)]
  · rw [h,same,same]
  · rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr (by omega)]

/-- Compare some padded bytes, then the rest. -/
theorem split (n : Nat) (u v : Bytes) (hu : Name u) (hv : Name v) :
    (lex (pad n u) (pad n v)).then (lex (u.drop n) (v.drop n)) = lex u v := by
  induction n generalizing u v with
  | zero => simp [pad,lex]
  | succ n ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simpa [pad,lex,same] using ih [] [] hu hv
      | cons y ys => simp [pad,lex,before y (hv y (by simp))]
    | cons x xs =>
      cases v with
      | nil => simp [pad,lex,after x (hu x (by simp))]
      | cons y ys =>
        have := ih xs ys (fun z h => hu z (by simp [h])) (fun z h => hv z (by simp [h]))
        simp only [pad,lex,List.drop_succ_cons,Ordering.then_assoc,this]

/-- When one side ends within the padded bytes, the lengths decide. -/
theorem short (n : Nat) (u v : Bytes) (hu : Name u) (hv : Name v) (end_ : u.length < n ∨ v.length < n) :
    (lex (pad n u) (pad n v)).then (Ord.compare u.length v.length) = lex u v := by
  induction n generalizing u v with
  | zero => omega
  | succ n ih =>
    cases u with
    | nil =>
      cases v with
      | nil =>
        have : lex (pad n []) (pad n []) = .eq := by have := split n [] [] hu hv; simpa [lex] using this
        simp [pad,lex,same,this]
      | cons y ys => simp [pad,lex,before y (hv y (by simp))]
    | cons x xs =>
      cases v with
      | nil => simp [pad,lex,after x (hu x (by simp))]
      | cons y ys =>
        have := ih xs ys (fun z h => hu z (by simp [h])) (fun z h => hv z (by simp [h])) (by simpa using end_)
        simp only [pad,lex,Ordering.then_assoc,List.length_cons,Nat.add_comm _ 1,shift,this]

/-- The value of bytes with the most significant one first. -/
def value : Bytes → Nat
  | [] => 0
  | x :: xs => x.val * 256 ^ xs.length + value xs

theorem value_lt (l : Bytes) : value l < 256 ^ l.length := by
  induction l with
  | nil => simp [value]
  | cons x xs ih =>
    have := x.hBounds
    change x.val < 256 at this
    have := Nat.mul_le_mul_right (256 ^ xs.length) (show x.val + 1 ≤ 256 by omega)
    rw [Nat.succ_mul] at this
    rw [value,List.length_cons,Nat.pow_succ]; omega

theorem value_compare (u v : Bytes) (h : u.length = v.length) : Ord.compare (value u) (value v) = lex u v := by
  induction u generalizing v with
  | nil => cases v with
    | nil => simp [value,lex,same]
    | cons => simp at h
  | cons x xs ih => cases v with
    | nil => simp at h
    | cons y ys =>
      have h : xs.length = ys.length := by simpa using h
      have a := value_lt xs
      have b := value_lt ys
      rw [lex,← ih ys h,value,value,h]
      rw [h] at a
      rcases Nat.lt_trichotomy x.val y.val with c | c | c
      · have := Nat.mul_le_mul_right (256 ^ ys.length) (Nat.succ_le_of_lt c)
        rw [Nat.succ_mul] at this
        rw [Nat.compare_eq_lt.mpr c,Nat.compare_eq_lt.mpr (by omega)]; rfl
      · rw [c,same,shift]; rfl
      · have := Nat.mul_le_mul_right (256 ^ ys.length) (Nat.succ_le_of_lt c)
        rw [Nat.succ_mul] at this
        rw [Nat.compare_eq_gt.mpr c,Nat.compare_eq_gt.mpr (by omega)]; rfl

theorem unsigned_append (l : Bytes) (x : Std.U8) : Stub.unsigned (l ++ [x]) = Stub.unsigned l + 256 ^ l.length * x.val := by
  induction l with
  | nil => simp [Stub.unsigned]
  | cons y ys ih => simp only [List.cons_append,Stub.unsigned,ih,List.length_cons,Nat.pow_succ]; ring

theorem unsigned_reverse (l : Bytes) : Stub.unsigned l.reverse = value l := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.reverse_cons,unsigned_append,ih,value,List.length_reverse]; ring

theorem order64 (a b : Std.U64) : core.cmp.impls.OrdU64.cmp a b = Ord.compare a.val b.val := rfl

/-- Little-endian words order eight bytes from the last one back. -/
theorem words (a b : Std.Array Std.U8 8#usize) :
    core.cmp.impls.OrdU64.cmp (core.num.U64.from_le_bytes a) (core.num.U64.from_le_bytes b) = lex a.val.reverse b.val.reverse := by
  have la : a.val.length = 8 := by simp
  have lb : b.val.length = 8 := by simp
  rw [order64,Stub.word64,Stub.word64,← value_compare _ _ (by simp),← unsigned_reverse,← unsigned_reverse,List.reverse_reverse,
    List.reverse_reverse]

/-- Copy up to eight bytes to the end of eight NULs. -/
theorem fill (t : Slice Std.U8) (i : Std.Usize) (h : i.val + t.val.length = 8) :
    ∃ (s : Slice Std.U8) (back : Slice Std.U8 → Std.Array Std.U8 8#usize),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8))
        (Array.repeat 8#usize 0#u8) {start := i} = ok (s,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s t = ok t ∧
      (back t).val = List.replicate i.val 0#u8 ++ t.val := by
  let z : Slice Std.U8 := (Array.repeat 8#usize 0#u8).to_slice
  have isz : z.val = List.replicate 8 0#u8 := by simp [z,Array.to_slice]
  have le : i ≤ z.length := by change i.val ≤ z.val.length; rw [isz]; simp; omega
  have run : core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut {start := i} z =
      ok (z.drop i,fun t => .from (z.val.setSlice! i.val t.val) (by simp)) := by
    simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,le,ite_true]
  refine ⟨_,_,(Straight.pass run _).trans rfl,?_,?_⟩
  · have : (z.drop i).len = t.len := by
      refine (UScalar.eq_equiv _ _).mpr ?_
      simp [isz]; omega
    simp only [core.slice.Slice.copy_from_slice,this,ite_true]
  · rw [Array.from_slice_val _ _ (by simp [isz])]
    simp only [Slice.from_val,isz,List.setSlice!]
    rw [show min t.val.length ((List.replicate 8 0#u8).length - i.val) = t.val.length by simp; omega,List.take_length]
    rw [List.take_replicate,List.drop_replicate,show min i.val 8 = i.val by omega,show 8 - (i.val + t.val.length) = 0 by omega,
      List.replicate_zero,List.append_nil]

/-- The last eight bytes at most, after enough NULs to make eight. -/
theorem tail_pad (l : Bytes) : (List.replicate (8 - l.length) 0#u8 ++ l.drop (l.length - 8)).reverse = pad 8 l.reverse := by
  rw [pad_eq,List.reverse_append,List.reverse_replicate,List.reverse_drop,List.length_reverse]
  congr 1
  by_cases h : 8 ≤ l.length
  · congr 1; omega
  · rw [List.take_of_length_le (by simp; omega),List.take_of_length_le (by simp; omega)]

theorem saturate (a b : Std.Usize) : (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  have small := a.hBounds
  change (BitVec.ofNat _ (max 0 (a.val - b.val))).toNat = _
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) small)).trans (by omega)

theorem lex_append (a b u v : Bytes) (h : a.length = b.length) : lex (a ++ u) (b ++ v) = (lex a b).then (lex u v) := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp at h
  | cons x xs ih => cases b with
    | nil => simp at h
    | cons y ys => simp only [List.cons_append,lex,ih ys (by simpa using h),Ordering.then_assoc]

theorem Name.reverse {l : Bytes} (h : Name l) : Name l.reverse := fun x m => h x (List.mem_reverse.mp m)

theorem narrow (x : Std.Usize) (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h

theorem enlarge (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.hBounds (Nat.pow_le_pow_right (by decide) ?_))
  change 32 ≤ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

end TailOrder
