import DriverLazyLimitLookup

/-! A strict cut also certifies a successful negative answer with the
array dimensions of the builder and returning hash calls. -/
open Aeneas Aeneas.Std Result bald_resolve_lazy_table
namespace DriverLazyLimit
set_option maxHeartbeats 2500000

/-- Both translations of the 19-bit Bloom index. -/
theorem slot (h : Std.U64) :
    ∃ i m, LazyTable.bloom_slot h = ok (i,m) ∧ i.val < 8192 ∧ m ≠ 0#u64 := by
  let hi : Std.U64 := ⟨h.bv >>> 45⟩
  let x := UScalar.cast .Usize hi
  let i : Std.Usize := ⟨x.bv >>> 6⟩
  let s := x &&& 63#usize
  let m : Std.U64 := ⟨(1#u64).bv <<< s.val⟩
  have upper : h >>> 45#i32 = ok hi ∧
      lift (Std.U64.wrapping_shr h (IScalar.hcast .U32 45#i32)) = ok hi :=
    ⟨Straight.shr h _ (by decide),rfl⟩
  have lower : x >>> 6#i32 = ok i ∧
      lift (Std.Usize.wrapping_shr x (IScalar.hcast .U32 6#i32)) = ok i := by
    have small : 6 < UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with b | b <;> simp [b]
    refine ⟨Straight.shr x _ ⟨by decide,small⟩,?_⟩
    apply congrArg ok
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    change x.bv.ushiftRight (6 % UScalarTy.Usize.numBits) = x.bv.ushiftRight 6
    rw [Nat.mod_eq_of_lt small]
  have lt : s.val < 64 := by
    rw [show s = x &&& 63#usize from rfl,UScalar.val_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have flag : 1#u64 <<< s = ok m ∧
      lift (Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 s)) = ok m := by
    constructor
    · change UScalar.shiftLeft 1#u64 s.val = _
      rw [UScalar.shiftLeft,ite_eq_left (show s.val < UScalarTy.U64.numBits from lt)]
      rfl
    · rw [Std.U64.wrapping_shl,UScalar.wrapping_shl,UScalar.cast_val_eq,
        Nat.mod_eq_of_lt (show s.val < 2^UScalarTy.U32.numBits by change s.val < 2^32; omega),
        Nat.mod_eq_of_lt (show s.val < UScalarTy.U64.numBits from lt)]
      rfl
  refine ⟨i,m,?_,?_,?_⟩
  · simp only [LazyTable.bloom_slot,upper,bind_ok]
    rw [lift,bind_ok]
    dsimp only [x] at lower
    simp only [lower,bind_ok]
    rw [lift,bind_ok]
    dsimp only [s,x] at flag
    simp only [flag,bind_ok]
  · have bound : h.val < 2^64 := h.bv.isLt
    have high : hi.val = h.val / 2^45 := Nat.shiftRight_eq_div_pow _ _
    have low : x.val ≤ hi.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
    change x.val >>> 6 < 8192
    rw [Nat.shiftRight_eq_div_pow]
    omega
  · have value : m.val = 2^s.val := by
      change (1#64 <<< s.val).toNat = _
      rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
      simp
      exact (show 2^s.val < 2^64 from Nat.pow_lt_pow_right (by decide) lt)
    intro zero
    rw [zero] at value
    exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2) (n := s.val))) value.symm

variable {σ : Type} [Foreign σ]

theorem filter_read (t : LazyTable) (h : Std.U64) (words : 8192 ≤ t.bloom.val.length) :
    ∃ b, t.may_contain h = ok b := by
  obtain ⟨i,m,run,lt,_⟩ := slot h
  have bound : i.val < t.bloom.val.length := by omega
  have read := List.getElem?_eq_getElem bound
  have found : t.bloom.index_usize i = ok t.bloom.val[i.val] := by
    simp [alloc.vec.Vec.index_usize,read]
  refine ⟨t.bloom.val[i.val] &&& m != 0#u64,?_⟩
  simp only [LazyTable.may_contain,run,bind_ok,alloc.vec.Vec.index_slice_index,lift]
  simp [found]

theorem probe_read (t : LazyTable) (h c : Std.U64) (n : Std.Usize)
    (size : t.shard_mask.val < t.shards.val.length) :
    ∃ o, t.probe h c n = ok o := by
  have lt : (index t h).val < t.shards.val.length := by
    rw [index,UScalar.val_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right size
  rw [probe]
  have found : t.shards.index_usize (index t h) = ok t.shards.val[(index t h).val] := by
    simp [alloc.vec.Vec.index_usize,lt]
  rw [found,bind_ok]
  exact ⟨_,rfl⟩

variable [Calls σ]

theorem rejected {t : LazyTable} {k : bald_input_name.NameHashKeys} {keyBytes : Slice Std.U8}
    {h c : Std.U64} {n limit : Std.Usize}
    (words : 8192 ≤ t.bloom.val.length) (size : t.shard_mask.val < t.shards.val.length)
    (route : bald_resolve_types.name_hash keyBytes = ok h)
    (confirm : bald_resolve_types.name_confirm k keyBytes = ok c)
    (cut : t.batch_name_limit n = ok limit) (long : limit.val < keyBytes.val.length) :
    t.entry_by_name k keyBytes = ok none := by
  obtain ⟨b,read⟩ := filter_read t h words
  obtain ⟨o,run⟩ := probe_read t h c keyBytes.len size
  have success : ∃ a, t.entry_by_name k keyBytes = ok a := by
    cases b <;> cases o <;>
      simp [LazyTable.entry_by_name,route,read,confirm,run,core.option.Option.map,
        P.Insts.CoreOpsFunctionFnOnceTupleSharedTableLazyEntryEntryRef.call_once,EntryRef.new]
  obtain ⟨a,done⟩ := success
  exact done.trans (congrArg ok (longer cut long done))

#print axioms slot
#print axioms filter_read
#print axioms probe_read
#print axioms rejected
end DriverLazyLimit
