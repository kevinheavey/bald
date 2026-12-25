import DynHashGroups

/-! The C-string entry point and GNU hash table dimensions. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_hash
namespace Relr.Dynamic.Index.Extracted
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false
open Mir

/-- The loop over the first 16 bytes says whether the name ends in them. -/
theorem first16 (s : Slice Std.U8) (i : Nat) (h : Std.U32) (xs : List Std.U8) (eq : s.val.drop i = xs) :
    gnu_hash_cstr_loop ⟨s,i⟩ h ⦃ r => (r.2 = none ∧ (bytes xs).contains 0 = false ∧ r.1.val = Mir.tail h.val (bytes xs)) ∨
      ∃ z, r.2 = some z ∧ (bytes xs).contains 0 = true ∧ z.val = Mir.tail h.val (bytes xs) ⦄ := by
  induction xs generalizing i h with
  | nil =>
    unfold gnu_hash_cstr_loop
    rw [loop.eq_1]
    simp [gnu_hash_cstr_loop.body,exhausted s i eq,bytes,Mir.tail]
  | cons x xs ih =>
    have rest : s.val.drop (i+1) = xs := by rw [← List.drop_drop,eq]; rfl
    unfold gnu_hash_cstr_loop
    rw [loop.eq_1]
    by_cases zero : x = 0#u8
    · simp [gnu_hash_cstr_loop.body,nextItem s i x xs eq,bytes,zero,Mir.tail]
    · have nz : x.bv ≠ 0#8 := fun e => zero (Std.U8.bv_eq_imp_eq _ _ e)
      specialize ih (i+1) (core.num.U32.wrapping_add (core.num.U32.wrapping_mul h 33#u32)
        (core.convert.num.FromU32U8.from x)) rest
      rw [update] at ih
      simp [gnu_hash_cstr_loop.body,nextItem s i x xs eq,zero,bytes,Mir.tail,nz,Ne.symm nz,lift]
      simpa [gnu_hash_cstr_loop,gnu_hash_cstr_loop.body,lift,bytes] using ih

theorem string (s : Slice Std.U8) :
    gnu_hash_cstr s ⦃ r => r.val = cstr (bytes s.val) ⦄ := by
  unfold gnu_hash_cstr
  by_cases empty : s.val = []
  · simp [core.slice.Slice.is_empty,Slice.length,empty,cstr,bytes,seed]
  by_cases lt : s.val.length < 16
  · simp [core.slice.Slice.is_empty,Slice.length,cstr,bytes,empty,lt]
    exact tailExact s 5381#u32
  · have long := Nat.le_of_not_lt lt
    simp [core.slice.Slice.is_empty,Slice.length,cstr,bytes,empty,lt,
      core.slice.index.SliceIndexRangeToUsizeSlice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,long,List.slice,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    apply WP.spec_bind (first16 _ 0 5381#u32 (s.val.take 16) (by simp))
    rintro ⟨r,o⟩ is
    have cut : bytes (s.val.take 16) = (s.val.map UScalar.bv).take 16 := by simp [bytes,List.map_take]
    rw [cut] at is
    rcases is with ⟨no,none_,value⟩ | ⟨z,yes,some_,value⟩
    · obtain rfl : o = none := no
      have none_ : 0#8 ∉ (s.val.map UScalar.bv).take 16 := by simpa using none_
      rw [ite_eq_right none_]
      refine WP.spec_mono (grouped (s.drop 16#usize) r) fun x is => ?_
      dsimp only at value
      rw [is,value]
      simp [bytes,List.map_drop,seed]
    · obtain rfl : o = some z := yes
      have some_ : 0#8 ∈ (s.val.map UScalar.bv).take 16 := by simpa using some_
      rw [ite_eq_left some_]
      change ok z ⦃ r => _ ⦄
      rw [WP.spec_ok]
      exact value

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
    have lim : n.val < 2^32 := n.bv.isLt
    have wide (x : Std.U32) : (core.convert.num.FromU64U32.from x).val = x.val := core.convert.num.FromU64U32.from_val_eq x
    obtain ⟨i1,a1,b1,v1⟩ := Straight.times64 (core.convert.num.FromU64U32.from n) 12#u64 (by rw [wide]; scalar_tac)
    obtain ⟨words,run,quotient⟩ := Straight.result (Std.U64.div_spec i1 (y := core.convert.num.FromU64U32.from bits) (by rw [wide]; omega))
    have quotient : words.val = n.val*12/bits.val := by rw [quotient,v1,wide,wide]; rfl
    have top : n.val * 12 / bits.val < 2^36 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    obtain ⟨i3,a3,b3,v3⟩ := Straight.plus64 words 1#u64 (by rw [quotient]; scalar_tac)
    have v3 : i3.val = n.val*12/bits.val+1 := by rw [v3,quotient]; rfl
    have a4 := Straight.shl 1#u64 30#i32 (by decide)
    have b4 := Straight.shlU64 1#u64 30#i32 (by decide)
    obtain ⟨most,v4,is⟩ : ∃ x : Std.U64, x.val = 2^30 ∧ x = ⟨(1#u64 : Std.U64).bv <<< (30#i32 : Std.I32).toNat⟩ := ⟨_,rfl,rfl⟩
    rw [← is] at a4 b4
    simp only [lift,bind_ok,a1,b1,run,a3,b3,a4,b4]
    step*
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
  have a := g.mask_words.bv.isLt
  have b := g.nbucket.bv.isLt
  have c := n.bv.isLt
  have wide (x : Std.U32) : (core.convert.num.FromU64U32.from x).val = x.val := core.convert.num.FromU64U32.from_val_eq x
  obtain ⟨i1,a1,b1,v1⟩ := Straight.times64 word (core.convert.num.FromU64U32.from g.mask_words) (by rw [wide]; scalar_tac)
  obtain ⟨i2,a2,b2,v2⟩ := Straight.plus64 16#u64 i1 (by rw [v1,wide]; scalar_tac)
  obtain ⟨i4,a4,b4,v4⟩ := Straight.times64 4#u64 (core.convert.num.FromU64U32.from g.nbucket) (by rw [wide]; scalar_tac)
  obtain ⟨i5,a5,b5,v5⟩ := Straight.plus64 i2 i4 (by rw [v2,v1,v4,wide,wide]; scalar_tac)
  obtain ⟨i7,a7,b7,v7⟩ := Straight.times64 4#u64 (core.convert.num.FromU64U32.from n) (by rw [wide]; scalar_tac)
  obtain ⟨r,a8,b8,v8⟩ := Straight.plus64 i5 i7 (by rw [v5,v2,v1,v4,v7,wide,wide,wide]; scalar_tac)
  simp only [lift,bind_ok,a1,b1,a2,b2,a4,b4,a5,b5,a7,b7,a8,b8,WP.spec_ok]
  rw [v8,v5,v2,v1,v4,v7,wide,wide,wide]; rfl

/-- The shape that Bald chooses meets what [the writer of the table](GnuTable.lean) assumes: there is a bucket, and the number of filter words is a power
of two. The size leaves room for exactly the header, the filter, the buckets and one word per symbol. -/
theorem usable (n : Std.U32) :
    (do let g ← GnuHashShape.new n 64#u32
        let size ← g.table_size n 8#u64
        ok (g,size)) ⦃ r => r.1.nbucket.val ≠ 0 ∧ (∃ e, r.1.mask_words.val = 2^e) ∧
          r.2.val = 16 + 8 * r.1.mask_words.val + 4 * r.1.nbucket.val + 4 * n.val ⦄ := by
  obtain ⟨g,run,buckets,words⟩ := Straight.result (dimensions n 64#u32 (by decide) 0)
  obtain ⟨size,run',sized⟩ := Straight.result (tableSize g n 8#u64 (by decide))
  simp only [run,run',bind_ok,bind_tc_ok,WP.spec_ok]
  refine ⟨?_,?_,sized⟩
  · rw [buckets]; simp only [shape]; omega
  · rw [words]; simp only [shape]
    split
    · exact ⟨0,rfl⟩
    · rcases Nat.le_total (2^((n.val*12/(64#u32 : Std.U32).val+1-1).log2+1)) (2^30) with h | h
      · exact ⟨_,Nat.min_eq_left h⟩
      · exact ⟨30,Nat.min_eq_right h⟩

#print axioms string
#print axioms dimensions
#print axioms tableSize
#print axioms usable

end Relr.Dynamic.Index.Extracted
