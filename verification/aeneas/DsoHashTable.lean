import HashedNames
import DsoStrings

/-! The GNU hash table as the parser finds it. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_dynamic
open Stub (field unsigned)
open bald_dso_gnu_hash bald_dso_tables HashedNames
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A sum that fits is exact without overflow checks. -/
theorem wrapping {x y z : Std.Usize} (h : ok (Std.Usize.wrapping_add x y) = ok z) (fits : x.val + y.val < Std.Usize.max) : z.val = x.val + y.val := by
  rw [← same h,Std.Usize.wrapping_add_val_eq]
  refine Nat.mod_eq_of_lt (Nat.lt_trans fits ?_)
  rw [UScalar.size_def]
  simp only [Std.Usize.max,Std.Usize.numBits_def]
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  omega

/-- A number of 32 bits always fits. -/
theorem fits_ok {i : Std.U32} {r o} {x : Std.Usize} (h : core.convert.num.ptr_try_from_impls.TryFromUsizeU32.try_from i = ok r)
    (kept : core.result.Result.ok r = ok o) (some_ : o = some x) : x.val = i.val := by
  subst some_
  have spec := core.convert.num.ptr_try_from_impls.TryFromUsizeU32.try_from.step_spec i
  rw [h] at spec
  simp only [WP.spec_ok] at spec
  cases r with
  | Err e => cases same kept
  | Ok y => cases same kept; simpa using spec

theorem kept_some {α ε : Type} {r : core.result.Result α ε} {o v} (h : core.result.Result.ok r = ok o) (some_ : o = some v) : r = .Ok v := by
  subst some_
  cases r with
  | Err e => cases same h
  | Ok y => cases same h; rfl

theorem times_ok {x y z : Std.Usize} {o} (h : lift (Usize.checked_mul x y) = ok o) (some_ : o = some z) : z.val = x.val * y.val := by
  subst some_
  have total := Usize.checked_mul_bv_spec x y
  rw [same h] at total
  exact total.2.1

theorem minus_ok {x y z : Std.Usize} {o} (h : lift (Usize.checked_sub x y) = ok o) (some_ : o = some z) : y.val + z.val = x.val := by
  subst some_
  have total := Usize.checked_sub_bv_spec x y
  rw [same h] at total
  have := total.2.1; have := total.1
  omega

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- A table that the reader accepts is safe to search, and covers all symbols from its first one on. -/
theorem table_ok (words : Casts σ U32.Insts.BytemuckPodPod 4 fun l x => x.val = unsigned l) (wides : Casts σ U64.Insts.BytemuckPodPod 8 fun l x => x.val = unsigned l)
    {bytes : Slice Std.U8} {symbols : Std.Usize} {elf32 : Bool} {g : GnuHash} (few : symbols.val < 2^60) (wide : 2^63 ≤ Std.Usize.max)
    (run : GnuHash.parse (σ := σ) bytes symbols elf32 = ok (some g)) :
    Table g ∧ g.symoffset.val + g.chains.val.length = symbols.val := by
  unfold GnuHash.parse at run
  have start : (16#usize : Std.Usize).val = 16 := rfl
  peel run with o0 w0
  pick run with nbucket e0
  peel run with o1 w1
  pick run with symoffset e1
  peel run with o2 w2
  pick run with size_ e2
  peel run with o3 w3
  pick run with shift e3
  peel run with r u1
  peel run with o4 k1
  pick run with size' e4
  have size_' := fits_ok u1 k1 e4
  peel run with unit pick_
  have unit_ : unit.val ≤ 8 ∧ 0 < unit.val := by split at pick_ <;> rw [← same pick_] <;> decide
  peel run with o5 m1
  pick run with span e5
  have span_ := times_ok m1 e5
  have b1 : size'.val < 2^32 := by rw [size_']; exact size_.hBounds
  have b2 : span.val < 2^36 := by rw [span_]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt b1) unit_.1) (by decide)
  peel run with bloom_end s1
  have bloom_ : bloom_end.val = 16 + span.val := by
    first | exact plus s1 | exact wrapping s1 (by omega)
  peel run with r u2
  peel run with o6 k2
  pick run with count e6
  have count_ := fits_ok u2 k2 e6
  have b3 : count.val < 2^32 := by rw [count_]; exact nbucket.hBounds
  peel run with o7 m2
  pick run with span2 e7
  have span2_ : span2.val = count.val * 4 := times_ok m2 e7
  peel run with buckets_end s2
  have buckets_ : buckets_end.val = bloom_end.val + span2.val := by
    first | exact plus s2 | exact wrapping s2 (by omega)
  peel run with r u3
  peel run with o8 k3
  pick run with skipped e8
  have skipped_ := fits_ok u3 k3 e8
  peel run with o9 m3
  pick run with rest e9
  have rest_ := minus_ok m3 e9
  peel run with o10 m4
  pick run with span3 e10
  have span3_ : span3.val = rest.val * 4 := times_ok m4 e10
  peel run with chains_end s3
  have chains_ : chains_end.val = buckets_end.val + span3.val := by
    first | exact plus s3 | exact wrapping s3 (by omega)
  skip run with someBuckets
  skip run with someWords
  skip run with small
  skip run with inside
  -- A part of the table holds as many numbers as its bytes.
  have part {T : Type} {pod : bytemuck.pod.Pod T} {n : Nat} {R} (layout : Casts σ pod n R) {a z : Std.Usize} {s r o} {t : Slice T}
      (cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes ⟨a,z⟩ = ok s)
      (cast : bytemuck.try_cast_slice (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod)
        (bytemuck.anybitpattern.AnyBitPattern.Blanket pod) s = ok r) (kept : core.result.Result.ok r = ok o) (some_ : o = some t) :
      t.val.length * n = z.val - a.val := by
    obtain rfl := kept_some kept some_
    obtain ⟨le,top,is⟩ := cut_ok cut
    rw [(layout.tried _ _ cast).1,is]
    simp only [field,List.length_take,List.length_drop]
    omega
  have nonzero {x : Std.U32} (h : ¬ x = 0#u32) : x.val ≠ 0 := fun z => h (UScalar.eq_of_val_eq z)
  -- What the parts give together, whatever the width of the filter's words.
  have finish {bloom : Bloom} {buckets chains : Slice Std.U32} (filter : match bloom with
        | .Wide b => b.val ≠ []
        | .Narrow b => b.val ≠ [])
      (l1 : buckets.val.length * 4 = buckets_end.val - bloom_end.val) (l2 : chains.val.length * 4 = chains_end.val - buckets_end.val) :
      Table ⟨symoffset,shift,bloom,buckets,chains⟩ ∧ symoffset.val + chains.val.length = symbols.val := by
    have n0 := nonzero someBuckets
    have len : buckets.val.length = count.val := by omega
    have all : chains.val.length = rest.val := by omega
    refine ⟨⟨?_,⟨by show 0 < buckets.val.length; omega,by show buckets.val.length < 2^32; omega⟩,filter,?_⟩,by omega⟩
    · have : ¬ 32 ≤ shift.val := small
      show shift.val < 32; omega
    · show symoffset.val + chains.val.length ≤ _; omega
  have n1 := nonzero someWords
  rcases tested run with ⟨narrow,run⟩ | ⟨broad,run⟩
  · have unit4 : unit.val = 4 := by rw [ite_eq_left narrow] at pick_; rw [← same pick_]; rfl
    peel run with s cut1
    peel run with r cast1
    peel run with o11 k5
    pick run with bloom e11
    peel run with s cut2
    peel run with r cast2
    peel run with o12 k6
    pick run with buckets e12
    peel run with s cut3
    peel run with r cast3
    peel run with o13 k7
    pick run with chains e13
    cases same run
    have len := part words cut1 cast1 k5 e11
    refine finish ?_ (part words cut2 cast2 k6 e12) (part words cut3 cast3 k7 e13)
    dsimp only
    intro none_
    rw [none_,start,bloom_,span_,unit4] at len
    simp at len
    omega
  · have unit8 : unit.val = 8 := by rw [ite_eq_right broad] at pick_; rw [← same pick_]; rfl
    peel run with s cut1
    peel run with r cast1
    peel run with o11 k5
    pick run with bloom e11
    peel run with s cut2
    peel run with r cast2
    peel run with o12 k6
    pick run with buckets e12
    peel run with s cut3
    peel run with r cast3
    peel run with o13 k7
    pick run with chains e13
    cases same run
    have len := part wides cut1 cast1 k5 e11
    refine finish ?_ (part words cut2 cast2 k6 e12) (part words cut3 cast3 k7 e13)
    dsimp only
    intro none_
    rw [none_,start,bloom_,span_,unit8] at len
    simp at len
    omega

#print axioms table_ok

end bald_dynamic
