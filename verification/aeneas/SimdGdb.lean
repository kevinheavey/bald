import Hash
import SimdScan
open Aeneas Aeneas.Std Result ControlFlow Error
open Aeneas.Std.FearlessSimd «hash»
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Gdb

def lower (b : BitVec 8) : BitVec 8 :=
  if b > 64#8 && b < 91#8 then b ||| 32#8 else b

/-- Pair low and high products, then follow the SIMD horizontal reduction. -/
def contribution (bytes : Array Std.U8 16#usize) (lo hi : Array Std.U32 8#usize) : BitVec 32 :=
  let byte := fun i : Nat => (lower (bytes.val[i]?.getD 0#u8).bv).setWidth 32
  let term := fun i : Nat =>
    byte i * (lo.val[i]?.getD 0#u32).bv + byte (i+8) * (hi.val[i]?.getD 0#u32).bv
  ((term 0 + term 4) + (term 2 + term 6)) + ((term 1 + term 5) + (term 3 + term 7))

theorem block_spec (b : Array Std.U8 16#usize) (lo hi : Array Std.U32 8#usize) :
    block () b lo hi = ok ⟨contribution b lo hi⟩ := by
  simp [block, bytes16, words, gt, lt, both, orByte, select, widen, extend, FearlessSimd.join,
    mul, add, sum, contribution, lower, Array.to_slice, lift]

def digit (b : Std.U8) : BitVec 32 := (lower b.bv).setWidth 32 - 113

def serial (r : BitVec 32) (b : Std.U8) : BitVec 32 := r * 67 + digit b

theorem expand {α} [Inhabited α] {n : Nat} (xs : List α) (h : xs.length = n) :
    xs = List.ofFn (fun i : Fin n => (xs[i.val]?).getD default) := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi _
    simp [hi]

theorem power16 : Array.index_usize POWERS 16#usize = ok 2661679937#u32 := by
  simp [Array.index_usize, POWERS, Array.make]

/-- Expand one fixed-width array and normalize the polynomial modulo 2^32.
The coefficients and bias here come from the Rust constants. -/
theorem weighted (b : Array Std.U8 16#usize) (r : BitVec 32) :
    r * 2661679937#32 + (contribution b hash.LO hash.HI - BIAS.bv) =
      b.val.foldl serial r := by
  conv => rhs; arg 3; rw [expand _ (show b.val.length = 16 by simp)]
  simp [contribution, hash.LO, hash.HI, BIAS, Array.make, List.ofFn_succ, serial, digit]
  grind

open core.slice.iter

/-- Fold over the unvisited suffix of an iterator. -/
theorem iterate {α : Type} (body : Iter α → Std.U32 → Result (ControlFlow (Iter α × Std.U32) Std.U32))
    (f : BitVec 32 → α → BitVec 32)
    (finish : ∀ (s : Slice α) (i : Nat) (r : Std.U32), s.val.length ≤ i →
       body ⟨s,i⟩ r = ok (done r))
    (next : ∀ (s : Slice α) (i : Nat) (r : Std.U32) (h : i < s.val.length),
       body ⟨s,i⟩ r = ok (cont (⟨s,i+1⟩, ⟨f r.bv s.val[i]⟩)))
    (s : Slice α) (i : Nat) (r : Std.U32) :
    loop (fun (it, r) => body it r) (⟨s,i⟩,r) =
      ok ⟨(s.val.drop i).foldl f r.bv⟩ := by
  rw [loop.eq_def]
  by_cases hi : i < s.val.length
  · simp only [next s i r hi, bind_ok, List.drop_eq_getElem_cons hi, List.foldl_cons]
    exact iterate body f finish next s (i+1) _
  · simp only [finish s i r (by omega), bind_ok, List.drop_eq_nil_of_le (by omega : s.val.length ≤ i)]
    rfl
termination_by s.val.length - i
decreasing_by omega

theorem tail (s : Slice Std.U8) (r : Std.U32) :
    hash_loop1 ⟨s,0⟩ r = ok ⟨s.val.foldl serial r.bv⟩ := by
  unfold hash_loop1
  apply iterate hash_loop1.body serial
  · intro t i a h
    simp [hash_loop1.body, IteratorSliceIter.next, Nat.not_lt.mpr h]
  · intro t i a h
    simp [hash_loop1.body, IteratorSliceIter.next, h, hash.core.num.U8.to_ascii_lowercase, lift, serial, digit, lower]
    rfl

theorem avx (s : Slice (Array Std.U8 16#usize)) (r : Std.U32) :
    hash_loop0 ⟨s,0⟩ () r = ok ⟨(s.val.flatMap (·.val)).foldl serial r.bv⟩ := by
  rw [List.foldl_flatMap]
  unfold hash_loop0
  apply iterate (hash_loop0.body ()) (fun acc a => a.val.foldl serial acc)
  · intro t i a h
    simp [hash_loop0.body, IteratorSliceIter.next, Nat.not_lt.mpr h]
  · intro t i a h
    simp [hash_loop0.body, IteratorSliceIter.next, h, block_spec, power16, lift]
    rw [← weighted]
    rfl

theorem power (i : Std.Usize) (hi : i.val < 8) :
    ∃ j, 7#usize - i = ok j ∧
      Array.index_usize scalar_hash.POWERS j = ok ⟨67 ^ (7-i.val)⟩ := by
  have h : ¬ (7#usize).val < i.val := by simp; omega
  change ∃ j, UScalar.sub 7#usize i = ok j ∧ _
  rw [UScalar.sub, ite_eq_right h]
  refine ⟨_, rfl, ?_⟩
  simp [Array.index_usize, scalar_hash.POWERS, Array.make]
  have hn : 7 - i.val < 2^System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have hx : (⟨BitVec.ofNat System.Platform.numBits (7 - i.val)⟩ : Std.Usize).val = 7 - i.val :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hn)
  rw [hx]
  generalize he : 7 - i.val = k
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with h|h|h|h|h|h|h|h <;> rw [h] <;> rfl

theorem term (c : Std.U8) :
    scalar_hash.closure.Insts.CoreOpsFunctionFnTupleU8U32.call () c = ok ⟨digit c⟩ := by
  simp [scalar_hash.closure.Insts.CoreOpsFunctionFnTupleU8U32.call,
    hash.core.num.U8.to_ascii_lowercase, lift, digit, lower]
  rfl

theorem shift (r a p z d e : BitVec 32)
    (h : (r * 67 + a) * p + z = d + a * p + e) : r * (p * 67) + z = d + e := by
  apply add_right_cancel (b := a * p)
  calc
    _ = (r * 67 + a) * p + z := by ring
    _ = d + a * p + e := h
    _ = _ := by ring

/-- For a partially consumed scalar block, the unconsumed digits contribute
their serial hash with the corresponding power of 67 on the incoming state. -/
theorem inner (s : Slice Std.U8) (h : s.val.length = 8) (i : Std.Usize)
    (sum : Std.U32) (hi : i.val ≤ 8) :
    ∃ z, scalar_hash_loop0_loop0 ⟨⟨s,i.val⟩, i⟩ sum = ok z ∧
      ∀ r : BitVec 32, r * 67 ^ (8 - i.val) + z.bv =
        sum.bv + (s.val.drop i.val).foldl serial r := by
  unfold scalar_hash_loop0_loop0
  rw [loop.eq_def]
  dsimp only
  rw [scalar_hash_loop0_loop0.body]
  by_cases hc : i.val < 8
  · have hn : i.val < s.val.length := by omega
    obtain ⟨j, hj, hjv⟩ := Scan.plus i 1#usize (by scalar_tac)
    simp at hjv
    have en : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter Std.U8) ⟨⟨s,i.val⟩,i⟩ =
        ok (some (i,s.val[i.val]), ⟨⟨s,j.val⟩,j⟩) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
        IteratorSliceIter.next, hn, hj, hjv]
      rfl
    obtain ⟨k,hk,hp⟩ := power i hc
    let acc : Std.U32 := ⟨sum.bv + digit s.val[i.val] * (67 : BitVec 32) ^ (7-i.val)⟩
    have hd : 8 - j.val < 8 - i.val := by omega
    obtain ⟨z, hz, hrec⟩ := inner s h j acc (by omega)
    refine ⟨z, ?_, ?_⟩
    · simp [en, term, lift, hk, hp]
      exact hz
    · intro r
      rw [List.drop_eq_getElem_cons hn, List.foldl_cons]
      specialize hrec (serial r s.val[i.val])
      rw [hjv, show 8 - (i.val + 1) = 7 - i.val by omega] at hrec
      rw [show 8 - i.val = 7 - i.val + 1 by omega, pow_succ]
      exact shift r (digit s.val[i.val]) _ _ _ _ hrec
  · have hn : ¬ i.val < s.val.length := by omega
    have en : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter Std.U8) ⟨⟨s,i.val⟩,i⟩ =
        ok (none, ⟨⟨s,i.val⟩,i⟩) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
        IteratorSliceIter.next, hn]
    simp [en, List.drop_eq_nil_of_le (show s.val.length ≤ i.val by omega),
      show 8 - i.val = 0 by omega, add_comm]
termination_by 8 - i.val
decreasing_by exact hd

theorem power8 : Array.index_usize scalar_hash.POWERS 8#usize = ok ⟨67 ^ 8⟩ := by
  simp [Array.index_usize, scalar_hash.POWERS, Array.make]
  rfl

theorem fallback (s : Slice (Array Std.U8 8#usize)) (r : Std.U32) :
    scalar_hash_loop0 ⟨s,0⟩ r = ok ⟨(s.val.flatMap (·.val)).foldl serial r.bv⟩ := by
  rw [List.foldl_flatMap]
  unfold scalar_hash_loop0
  apply iterate scalar_hash_loop0.body (fun acc a => a.val.foldl serial acc)
  · intro t i a h
    simp [scalar_hash_loop0.body, IteratorSliceIter.next, Nat.not_lt.mpr h]
  · intro t i a h
    let b := t.val[i]
    obtain ⟨z, hz, he⟩ := inner (Array.to_slice b) (by simp [Array.to_slice])
      0#usize 0#u32 (by simp)
    specialize he a.bv
    simp [Array.to_slice] at he
    simp [scalar_hash_loop0.body, IteratorSliceIter.next, h, power8, lift, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    simp at hz
    erw [hz, ← he]
    rw [bind_ok]
    rfl

theorem chunkPrefix (xs : List Std.U8) (w n : Nat) :
    (List.ofFn (fun i : Fin n => (xs.drop (i.val * w)).take w)).flatten =
      xs.take (n * w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, Nat.succ_mul, List.take_add, ← ih]
    simp

theorem chunks (s : Slice Std.U8) (w : Std.Usize) (hw : w.val ≠ 0) :
    ∃ blocks rest, core.slice.Slice.as_chunks w s = ok (blocks, rest) ∧
      blocks.val.flatMap (·.val) ++ rest.val = s.val := by
  unfold core.slice.Slice.as_chunks
  rw [ite_eq_right hw]
  refine ⟨_, _, rfl, ?_⟩
  simp [List.flatMap_def, List.map_ofFn, Function.comp_def,
    chunkPrefix]

theorem simd (s : Slice Std.U8) :
    hash.hash () s = ok ⟨s.val.foldl serial 0⟩ := by
  obtain ⟨bs,t,h,eq⟩ := chunks s 16#usize (by simp)
  simp [hash.hash, h, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    avx, tail]
  rw [← eq, List.foldl_append]

theorem scalarTail (s : Slice Std.U8) (r : Std.U32) :
    scalar_hash_loop1 ⟨s,0⟩ r = ok ⟨s.val.foldl serial r.bv⟩ := by
  unfold scalar_hash_loop1
  apply iterate scalar_hash_loop1.body serial
  · intro t i a h
    simp [scalar_hash_loop1.body, IteratorSliceIter.next, Nat.not_lt.mpr h]
  · intro t i a h
    simp [scalar_hash_loop1.body, IteratorSliceIter.next, h, scalar_hash.closure.Insts.CoreOpsFunctionFnTupleU8U32.call, hash.core.num.U8.to_ascii_lowercase, lift, serial, digit, lower]
    rfl

theorem scalar (s : Slice Std.U8) :
    scalar_hash s = ok ⟨s.val.foldl serial 0⟩ := by
  obtain ⟨bs,t,h,eq⟩ := chunks s 8#usize (by simp)
  have ht (r : Std.U32) : scalar_hash_loop1 ⟨t,0⟩ r = ok ⟨t.val.foldl serial r.bv⟩ := scalarTail t r
  simp [scalar_hash, h, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    fallback, ht]
  rw [← eq, List.foldl_append]

theorem equivalent (s : Slice Std.U8) : hash.hash () s = scalar_hash s := by
  rw [simd, scalar]

#print axioms equivalent
end Gdb
