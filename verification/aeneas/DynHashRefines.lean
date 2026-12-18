import DynHashGroups

/-! The C-string entry point and GNU hash table dimensions. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_hash
namespace Relr.Dynamic.Index.Extracted
open Mir

def shortName (h : Nat) (xs ys : List Mir.Byte) :=
  let v := Mir.tail h xs
  if xs.contains 0 then v else blocks v ys

theorem first16 (src s : Slice Std.U8) (i : Nat) (h : Std.U32)
    (xs : List Std.U8) (eq : s.val.drop i = xs) (long : 16 ≤ src.val.length) :
    gnu_hash_cstr_loop ⟨s,i⟩ src h ⦃ r =>
      r.val = shortName h.val (bytes xs) (bytes (src.val.drop 16)) ⦄ := by
  induction xs generalizing i h with
  | nil =>
    unfold gnu_hash_cstr_loop
    rw [loop.eq_1]
    simp [gnu_hash_cstr_loop.body, exhausted s i eq, shortName, bytes, Mir.tail,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index, Slice.length, long]
    step with grouped
    simpa [List.slice] using r_post
  | cons x xs ih =>
    have rest : s.val.drop (i+1) = xs := by rw [← List.drop_drop, eq]; rfl
    unfold gnu_hash_cstr_loop
    rw [loop.eq_1]
    by_cases zero : x = 0#u8
    · simp [gnu_hash_cstr_loop.body, nextItem s i x xs eq, shortName, bytes, zero, Mir.tail]
    · have nz : x.bv ≠ 0#8 := fun e => zero (Std.U8.bv_eq_imp_eq _ _ e)
      specialize ih (i+1) (core.num.U32.wrapping_add (core.num.U32.wrapping_mul h 33#u32)
        (core.convert.num.FromU32U8.from x)) rest
      rw [update] at ih
      simp [gnu_hash_cstr_loop.body, nextItem s i x xs eq, zero, shortName, bytes, Mir.tail,
        nz, Ne.symm nz, lift]
      simpa [gnu_hash_cstr_loop, gnu_hash_cstr_loop.body, lift, bytes, shortName] using ih

theorem string (s : Slice Std.U8) :
    gnu_hash_cstr s ⦃ r => r.val = cstr (bytes s.val) ⦄ := by
  unfold gnu_hash_cstr
  by_cases empty : s.val = []
  · simp [core.slice.Slice.is_empty, Slice.length, empty, cstr, bytes, seed]
  by_cases lt : s.val.length < 16
  · simp [core.slice.Slice.is_empty, Slice.length, cstr, bytes, empty, lt]
    exact tailExact s 5381#u32
  · have long := Nat.le_of_not_lt lt
    simp [core.slice.Slice.is_empty, Slice.length, cstr, bytes, empty, lt,
      core.slice.index.SliceIndexRangeToUsizeSlice.index, long, List.slice,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    step with first16 (xs := s.val.take 16) (long := long)
    all_goals simp [shortName, seed, bytes, List.map_take, List.map_drop] at *
    assumption

theorem dimensions (n bits : Std.U32) (pos : 0 < bits.val) (first : Nat) :
    GnuHashShape.new n bits ⦃ g =>
      g.nbucket.val = (shape first n.val bits.val).buckets ∧
      g.mask_words.val = (shape first n.val bits.val).words ⦄ := by
  unfold GnuHashShape.new
  split
  · subst n
    simp [lift, shape, core.cmp.impls.OrdU32.max]
    step*
    simp [i_post]
  · rename_i nz
    simp only [lift, bind_ok]
    step*
    all_goals
      have lim : n.val < 2^32 := n.bv.isLt
      have top : n.val * 12 / bits.val < 2^36 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    case hmax =>
      simp_all [Std.U64.max, Std.U64.numBits]
      omega
    case fit =>
      simp_all [UScalar.ceilPow2, UScalarTy.numBits]
      split
      · decide
      · change 2 ^ ((n.val * 12 / bits.val).log2 + 1) < 2 ^ 64
        apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
        have l : (n.val * 12 / bits.val).log2 < 36 := (Nat.log2_lt (by have e := Nat.div_pos (by omega : bits.val ≤ n.val * 12) pos; omega)).mpr top
        omega
    simp_all [shape, core.cmp.impls.OrdU32.max, core.cmp.impls.OrdU64.min, UScalar.cast_val_eq,
      UScalar.ceilPow2, Std.U64.size, Std.U64.numBits]
    split_ifs <;> simp_all <;> omega

theorem tableSize (g : GnuHashShape) (n : Std.U32) (word : Std.U64) (small : word.val ≤ 8) :
    g.table_size n word ⦃ r => r.val =
      16 + word.val * g.mask_words.val + 4 * g.nbucket.val + 4 * n.val ⦄ := by
  unfold GnuHashShape.table_size
  have bounded : word.val * g.mask_words.val < 2^36 := by
    have := Nat.mul_le_mul_right g.mask_words.val small
    have lim : g.mask_words.val < 2^32 := g.mask_words.bv.isLt
    omega
  simp only [lift, bind_ok]
  step*

#print axioms plain
#print axioms string
#print axioms dimensions
#print axioms tableSize

end Relr.Dynamic.Index.Extracted
