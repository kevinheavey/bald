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

/-- The low bytes of a slice are a number. -/
def Reads_ {ty : UScalarTy} (l : List Std.U8) (x : UScalar ty) : Prop := x.val = unsigned l

/-- The table has the numbers of these bytes, in the order of the GNU format: the header, the filter, the buckets and the chains. -/
structure Spells (bytes : List Std.U8) (narrow : Bool) (g : GnuHash) : Prop where
  first : g.symoffset.val = unsigned (field bytes 4 4)
  shift : g.shift.val = unsigned (field bytes 12 4)
  filter : match g.bloom with
    | .Wide w => narrow = false ∧ Rows 8 Reads_ (field bytes 16 (unsigned (field bytes 8 4) * 8)) w.val
    | .Narrow w => narrow = true ∧ Rows 4 Reads_ (field bytes 16 (unsigned (field bytes 8 4) * 4)) w.val
  buckets : Rows 4 Reads_ (field bytes (16 + unsigned (field bytes 8 4) * (if narrow then 4 else 8)) (unsigned (field bytes 0 4) * 4)) g.buckets.val
  chains : ∃ n, Rows 4 Reads_ (field bytes (16 + unsigned (field bytes 8 4) * (if narrow then 4 else 8) + unsigned (field bytes 0 4) * 4) n) g.chains.val

set_option linter.unusedSimpArgs false in
/-- A number of the header. -/
theorem word_ok {bytes : Slice Std.U8} {i : Std.Usize} {v : Std.U32} (small : i.val < 4)
    (h : GnuHash.parse.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionU32.call bytes i = ok (some v)) : v.val = unsigned (field bytes.val (i.val*4) 4) := by
  obtain ⟨z,times1,times2,z_⟩ := Straight.timesSize i 4#usize (by have := Usize.max_def; scalar_tac)
  have z_ : z.val = i.val*4 := z_
  unfold GnuHash.parse.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionU32.call bald_binary_read.endian.ByteOrder.read.default
    bald_binary_read.endian.Endian.read at h
  simp only [times1,times2,lift,Std.bind_ok] at h
  pick h with stop e
  have stop_ : stop.val = z.val + 4 := by
    have := added (x := z) (y := U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE) (z := stop) (by rw [e]; rfl)
    rw [this,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE]; rfl
  peel h with o1 cut
  pick h with s e1
  subst e1
  have s_ : s.val = field bytes.val z.val 4 := by
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get] at cut
    split at cut
    · have := same cut
      cases this
      simp only [Slice.from_val,List.slice,field]
      congr 1; omega
    · cases same cut
  peel h with r copied
  peel h with o2 kept
  pick h with a e2
  subst e2
  obtain ⟨a',copy,av⟩ := Stub.four s (by
    change core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s = _ at copied
    unfold core.array.TryFromArrayCopySlice.try_from at copied
    split at copied
    · rename_i len; simpa using len
    · cases same copied; cases same kept)
  have : r = .Ok a' := same (copied.symm.trans copy)
  subst this
  cases same kept
  peel h with t from_
  cases same h
  have v_ : core.num.U32.from_le_bytes a = v := by
    simpa [U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.from_bytes,bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN] using from_
  rw [← v_,Stub.word32,av,s_,z_]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- A table that the reader accepts is safe to search, and covers all symbols from its first one on. -/
theorem table_ok (words : Casts σ U32.Insts.BytemuckPodPod 4 fun l x => x.val = unsigned l) (wides : Casts σ U64.Insts.BytemuckPodPod 8 fun l x => x.val = unsigned l)
    {bytes : Slice Std.U8} {symbols : Std.Usize} {elf32 : Bool} {g : GnuHash} (few : symbols.val < 2^60) (wide : 2^63 ≤ Std.Usize.max)
    (run : GnuHash.parse (σ := σ) bytes symbols elf32 = ok (some g)) :
    Table g ∧ g.symoffset.val + g.chains.val.length = symbols.val ∧ Spells bytes.val elf32 g := by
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
      t.val.length * n = z.val - a.val ∧ Rows n R (field bytes.val a.val (z.val - a.val)) t.val := by
    obtain rfl := kept_some kept some_
    obtain ⟨le,top,is⟩ := cut_ok cut
    have rows := layout.tried _ _ cast
    refine ⟨?_,by rw [← is]; exact rows⟩
    rw [rows.1,is]
    simp only [field,List.length_take,List.length_drop]
    omega
  have n0_ : nbucket.val = unsigned (field bytes.val 0 4) := word_ok (i := 0#usize) (by decide) (by rw [w0,e0])
  have n1_ : symoffset.val = unsigned (field bytes.val 4 4) := word_ok (i := 1#usize) (by decide) (by rw [w1,e1])
  have n2_ : size_.val = unsigned (field bytes.val 8 4) := word_ok (i := 2#usize) (by decide) (by rw [w2,e2])
  have n3_ : shift.val = unsigned (field bytes.val 12 4) := word_ok (i := 3#usize) (by decide) (by rw [w3,e3])
  have unit_is : unit.val = if elf32 then 4 else 8 := by cases elf32 <;> simp at pick_ <;> rw [← pick_] <;> rfl
  have nonzero {x : Std.U32} (h : ¬ x = 0#u32) : x.val ≠ 0 := fun z => h (UScalar.eq_of_val_eq z)
  -- What the parts give together, whatever the width of the filter's words.
  have finish {bloom : Bloom} {buckets chains : Slice Std.U32} (filter : match bloom with
        | .Wide b => b.val ≠ [] ∧ elf32 = false ∧ Rows 8 Reads_ (field bytes.val 16 (bloom_end.val - 16)) b.val
        | .Narrow b => b.val ≠ [] ∧ elf32 = true ∧ Rows 4 Reads_ (field bytes.val 16 (bloom_end.val - 16)) b.val)
      (l1 : buckets.val.length * 4 = buckets_end.val - bloom_end.val ∧ Rows 4 Reads_ (field bytes.val bloom_end.val (buckets_end.val - bloom_end.val)) buckets.val)
      (l2 : chains.val.length * 4 = chains_end.val - buckets_end.val ∧ Rows 4 Reads_ (field bytes.val buckets_end.val (chains_end.val - buckets_end.val)) chains.val) :
      Table ⟨symoffset,shift,bloom,buckets,chains⟩ ∧ symoffset.val + chains.val.length = symbols.val ∧
        Spells bytes.val elf32 ⟨symoffset,shift,bloom,buckets,chains⟩ := by
    obtain ⟨l1,r1⟩ := l1
    obtain ⟨l2,r2⟩ := l2
    have some_ : match (generalizing := false) bloom with
        | .Wide b => b.val ≠ []
        | .Narrow b => b.val ≠ [] := by cases bloom <;> exact filter.1
    have at1 : bloom_end.val = 16 + unsigned (field bytes.val 8 4) * (if elf32 then 4 else 8) := by rw [bloom_,span_,size_',n2_,unit_is]
    have at2 : buckets_end.val - bloom_end.val = unsigned (field bytes.val 0 4) * 4 := by rw [buckets_,span2_,count_,n0_]; omega
    have at3 : buckets_end.val = bloom_end.val + unsigned (field bytes.val 0 4) * 4 := by omega
    have spells : Spells bytes.val elf32 ⟨symoffset,shift,bloom,buckets,chains⟩ := by
      refine ⟨n1_,n3_,?_,by rw [← at1,← at2]; exact r1,_,by rw [← at1,← at3]; exact r2⟩
      cases bloom with
      | Wide b => obtain ⟨_,no,rows⟩ := filter; refine ⟨no,?_⟩; rwa [at1,no,Nat.add_sub_cancel_left] at rows
      | Narrow b => obtain ⟨_,yes,rows⟩ := filter; refine ⟨yes,?_⟩; rwa [at1,yes,Nat.add_sub_cancel_left] at rows
    have filter := some_
    have n0 := nonzero someBuckets
    have len : buckets.val.length = count.val := by omega
    have all : chains.val.length = rest.val := by omega
    refine ⟨⟨?_,⟨by show 0 < buckets.val.length; omega,by show buckets.val.length < 2^32; omega⟩,filter,?_⟩,by omega,spells⟩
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
    obtain ⟨len,rows⟩ := part words cut1 cast1 k5 e11
    refine finish ⟨?_,by simpa using narrow,rows⟩ (part words cut2 cast2 k6 e12) (part words cut3 cast3 k7 e13)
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
    obtain ⟨len,rows⟩ := part wides cut1 cast1 k5 e11
    refine finish ⟨?_,by simpa using broad,rows⟩ (part words cut2 cast2 k6 e12) (part words cut3 cast3 k7 e13)
    intro none_
    rw [none_,start,bloom_,span_,unit8] at len
    simp at len
    omega

#print axioms table_ok

end bald_dynamic
