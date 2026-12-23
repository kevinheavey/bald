import MachoChainFormat

/-! What a patch reads and changes in the import records of an image. -/
open Aeneas Aeneas.Std Result
open bald_macho_chain_encoding hiding pack
open bald_macho_chain_encoding.imports
open MachoLink.Tables (pack fits fits_cons fits_nil twos signedFits)
open MachoLink.Tables.Chain (Import importFields ordinal)
namespace MachoChainImports
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem at_ {n : Nat} (k : Nat) (h : k < n) : (1#n <<< k).toNat = 2 ^ k := by
  have big : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt big,Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)

private theorem single {n : Nat} (w : BitVec n) (k : Nat) (h : k < n) :
    (w &&& 1#n <<< k).toNat = 2 ^ k * (w.toNat / 2 ^ k % 2) := by
  rw [BitVec.toNat_and,at_ k h,Nat.and_two_pow,Nat.testBit_eq_decide_div_mod_eq,Nat.mul_comm]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one (w.toNat / 2 ^ k) with e | e <;> simp [e]

/-- A single bit, as the code tests it. -/
private theorem flag (w : BitVec 64) (k : Nat) (h : k < 64) (b : Bool) (is : w.toNat / 2 ^ k % 2 = b.toNat) :
    ((⟨w &&& 1#64 <<< k⟩ : Std.U64) != 0#u64) = b := by
  rw [OrFields.nonzero,single w k h,is]
  have := Nat.two_pow_pos k
  cases b <;> simp

private theorem minus (x y : Std.I64) (lo : -2 ^ 63 ≤ x.val - y.val) (hi : x.val - y.val < 2 ^ 63) :
    (∃ z, x - y = ok z ∧ z.val = x.val - y.val) ∧ (Std.I64.wrapping_sub x y).val = x.val - y.val := by
  constructor
  · obtain ⟨z,h,e⟩ := Straight.result (Std.I64.sub_spec (x := x) (y := y) (by scalar_tac) (by scalar_tac))
    exact ⟨z,h,e⟩
  · rw [Std.I64.wrapping_sub_val_eq]
    simp only [Int.bmod_def]
    norm_num at *
    split_ifs <;> omega

private theorem back {n : Nat} (hn : n = 8 ∨ n = 16) {o : MachoLink.Origin} {v : Nat} (h : ordinal n o = .ok v) :
    (if 2 ^ n - 16 < v then (v : Int) - 2 ^ n else v) = dylib o ∧ v < 2 ^ n := by
  rcases hn with rfl | rfl <;> cases o <;>
    simp only [ordinal,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,decide_eq_true_eq,
      Except.ok.injEq] at h
  all_goals first
    | (subst h; simp [dylib])
    | (obtain ⟨_,_,rfl⟩ := h; simp only [dylib]; split_ifs <;> omega)

private theorem signed (x : BitVec 64) (d : Int) (h : signedFits 64 d = true) (is : x.toNat = twos 64 d) :
    (⟨x⟩ : Std.I64).val = d := by
  change x.toInt = d
  simp only [signedFits,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [BitVec.toInt_eq_toNat_cond,is]
  simp only [twos]
  split_ifs <;> omega

private theorem signed32 (x : BitVec 32) (d : Int) (h : signedFits 32 d = true) (is : x.toNat = twos 32 d) :
    x.toInt = d := by
  simp only [signedFits,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [BitVec.toInt_eq_toNat_cond,is]
  simp only [twos]
  split_ifs <;> omega

/-- The library number that the code makes from the bits of the field. -/
private theorem number (x : Std.U64) (n : Nat) (hn : n = 8 ∨ n = 16) {o : MachoLink.Origin} (h : ordinal n o = .ok x.val)
    (limit whole : Std.I64) (hl : limit.val = 2 ^ n - 16) (hw : whole.val = 2 ^ n) :
    (∃ z, (if UScalar.hcast .I64 x > limit then UScalar.hcast .I64 x - whole else ok (UScalar.hcast .I64 x)) = ok z ∧
      z.val = dylib o) ∧
    ∃ z, (if UScalar.hcast .I64 x > limit then ok (Std.I64.wrapping_sub (UScalar.hcast .I64 x) whole)
      else ok (UScalar.hcast .I64 x)) = ok z ∧ z.val = dylib o := by
  obtain ⟨is,less⟩ := back hn h
  have low : x.val < 2 ^ 16 := by rcases hn with rfl | rfl <;> omega
  have v : (UScalar.hcast .I64 x : Std.I64).val = x.val := by
    have low : x.bv.toNat < 2 ^ 16 := low
    change (x.bv.setWidth 64).toInt = (x.bv.toNat : Int)
    rw [BitVec.setWidth_eq,BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega
  generalize UScalar.hcast .I64 x = y at v ⊢
  have c : (y > limit) ↔ limit.val < y.val := by scalar_tac
  have big : (2 : Int) ^ n ≤ 2 ^ 16 := by rcases hn with rfl | rfl <;> decide
  have pos : (2 : Int) ^ 8 ≤ 2 ^ n := by rcases hn with rfl | rfl <;> decide
  obtain ⟨⟨z,z1,z2⟩,z3⟩ := minus y whole (by omega) (by omega)
  have turn : (limit.val < y.val) ↔ 2 ^ n - 16 < x.val := by
    rw [hl,v]; rcases hn with rfl | rfl <;> omega
  simp only [c,turn]
  split_ifs at is ⊢
  · exact ⟨⟨z,z1,by omega⟩,_,rfl,by omega⟩
  · exact ⟨⟨y,rfl,by omega⟩,_,rfl,by omega⟩

/-- `read_import` reads what the reference wrote: the first number is the
record's first word and the second is its addend, if it has one. -/
theorem read (f : ImportFormat) (place : Nat) (i : Import) {l : List (Nat × Nat)}
    (fields : importFields (kind f) place i = .ok l) (w a : Std.U64)
    (is : l.map (·.2) = if f = .Plain then [w.val] else [w.val,a.val]) :
    ∃ row, read_import f w a = ok row ∧ Says row i ∧ row.name_offset.val = place := by
  cases f with
  | Plain =>
    simp only [kind,importFields,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,Bool.and_eq_true,
      decide_eq_true_eq,fits_cons,fits_nil,and_true] at fields
    obtain ⟨o,ho,_,⟨⟨so,sw,sn⟩,none_⟩,rfl⟩ := fields
    simp only [List.map_cons,List.map_nil,ite_true,List.cons.injEq,and_true,pack] at is
    have sum : w.bv.toNat = o+2^8*(i.optional.toNat+2^1*(place+2^23*0)) := is.symm
    have num : (w &&& 255#u64).val = o := by
      change (w.bv &&& 255#64).toNat = o
      rw [OrFields.mask _ _ 8 (by decide),sum]; omega
    have bit := flag w.bv 8 (by decide) i.optional (by rw [sum]; omega)
    have spot : ((w.bv >>> 9 &&& 8388607#64).setWidth 32).toNat = place := by
      rw [BitVec.toNat_setWidth,OrFields.mask _ _ 23 (by decide),OrFields.high,sum]; omega
    obtain ⟨⟨z,z1,z2⟩,z',z3,z4⟩ := number (w &&& 255#u64) 8 (.inl rfl) (by rw [num]; exact ho) 240#i64 256#i64 (by decide) (by decide)
    first
      | (refine ⟨⟨z,i.optional,⟨(w.bv >>> 9 &&& 8388607#64).setWidth 32⟩,0#i64⟩,?_,⟨z2,rfl,none_.symm⟩,spot⟩
         straight [read_import,weak_bit,core.num.U64.cast_signed,core.num.U32.cast_signed]
         simp only [z1,Bool.false_eq_true,ite_true,ite_false,bind_ok]
         rw [← bit]; rfl)
      | (refine ⟨⟨z',i.optional,⟨(w.bv >>> 9 &&& 8388607#64).setWidth 32⟩,0#i64⟩,?_,⟨z4,rfl,none_.symm⟩,spot⟩
         straight [read_import,weak_bit,core.num.U64.cast_signed,core.num.U32.cast_signed]
         simp only [z3,Bool.false_eq_true,ite_true,ite_false,bind_ok]
         rw [← bit]; rfl)
  | Addend =>
    simp only [kind,importFields,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,Bool.and_eq_true,
      decide_eq_true_eq,fits_cons,fits_nil,and_true] at fields
    obtain ⟨o,ho,_,⟨⟨so,sw,sn⟩,far⟩,rfl⟩ := fields
    simp only [List.map_cons,List.map_nil,reduceCtorEq,ite_false,List.cons.injEq,and_true,pack] at is
    have sum : w.bv.toNat = o+2^8*(i.optional.toNat+2^1*(place+2^23*0)) := is.1.symm
    have half : (a.bv.setWidth 32).toNat = twos 32 i.addend := by
      have e : a.bv.toNat = twos 32 i.addend := is.2.symm
      have := (MachoLink.Tables.untwos_twos 31 far).2
      rw [BitVec.toNat_setWidth,e]; generalize twos 32 i.addend = t at this ⊢; exact Nat.mod_eq_of_lt this
    have add : (core.convert.num.FromI64I32.from ⟨a.bv.setWidth 32⟩).val = i.addend := by
      rw [← signed32 _ _ far half]
      change ((a.bv.setWidth 32).signExtend 64).toInt = _
      exact BitVec.toInt_signExtend_of_le (by decide)
    have num : (w &&& 255#u64).val = o := by
      change (w.bv &&& 255#64).toNat = o
      rw [OrFields.mask _ _ 8 (by decide),sum]; omega
    have bit := flag w.bv 8 (by decide) i.optional (by rw [sum]; omega)
    have spot : ((w.bv >>> 9 &&& 8388607#64).setWidth 32).toNat = place := by
      rw [BitVec.toNat_setWidth,OrFields.mask _ _ 23 (by decide),OrFields.high,sum]; omega
    obtain ⟨⟨z,z1,z2⟩,z',z3,z4⟩ := number (w &&& 255#u64) 8 (.inl rfl) (by rw [num]; exact ho) 240#i64 256#i64 (by decide) (by decide)
    first
      | (refine ⟨⟨z,i.optional,⟨(w.bv >>> 9 &&& 8388607#64).setWidth 32⟩,core.convert.num.FromI64I32.from ⟨a.bv.setWidth 32⟩⟩,?_,⟨z2,rfl,add⟩,spot⟩
         straight [read_import,weak_bit,core.num.U64.cast_signed,core.num.U32.cast_signed]
         simp only [z1,Bool.false_eq_true,ite_true,ite_false,bind_ok]
         rw [← bit]; rfl)
      | (refine ⟨⟨z',i.optional,⟨(w.bv >>> 9 &&& 8388607#64).setWidth 32⟩,core.convert.num.FromI64I32.from ⟨a.bv.setWidth 32⟩⟩,?_,⟨z4,rfl,add⟩,spot⟩
         straight [read_import,weak_bit,core.num.U64.cast_signed,core.num.U32.cast_signed]
         simp only [z3,Bool.false_eq_true,ite_true,ite_false,bind_ok]
         rw [← bit]; rfl)
  | Wide =>
    simp only [kind,importFields,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,Bool.and_eq_true,
      decide_eq_true_eq,fits_cons,fits_nil,and_true] at fields
    obtain ⟨o,ho,_,⟨⟨so,sw,_,sn⟩,far⟩,rfl⟩ := fields
    simp only [List.map_cons,List.map_nil,reduceCtorEq,ite_false,List.cons.injEq,and_true,pack] at is
    have sum : w.bv.toNat = o+2^16*(i.optional.toNat+2^1*(0+2^15*(place+2^32*0))) := is.1.symm
    have add : (⟨a.bv⟩ : Std.I64).val = i.addend := signed _ _ far is.2.symm
    have num : (w &&& 65535#u64).val = o := by
      change (w.bv &&& 65535#64).toNat = o
      rw [OrFields.mask _ _ 16 (by decide),sum]; omega
    have bit := flag w.bv 16 (by decide) i.optional (by rw [sum]; omega)
    have spot : ((w.bv >>> 32).setWidth 32).toNat = place := by
      rw [BitVec.toNat_setWidth,OrFields.high,sum]; omega
    obtain ⟨⟨z,z1,z2⟩,z',z3,z4⟩ := number (w &&& 65535#u64) 16 (.inr rfl) (by rw [num]; exact ho) 65520#i64 65536#i64 (by decide) (by decide)
    first
      | (refine ⟨⟨z,i.optional,⟨(w.bv >>> 32).setWidth 32⟩,⟨a.bv⟩⟩,?_,⟨z2,rfl,add⟩,spot⟩
         straight [read_import,weak_bit,core.num.U64.cast_signed,core.num.U32.cast_signed]
         simp only [z1,Bool.false_eq_true,ite_true,ite_false,bind_ok]
         rw [← bit]; rfl)
      | (refine ⟨⟨z',i.optional,⟨(w.bv >>> 32).setWidth 32⟩,⟨a.bv⟩⟩,?_,⟨z4,rfl,add⟩,spot⟩
         straight [read_import,weak_bit,core.num.U64.cast_signed,core.num.U32.cast_signed]
         simp only [z3,Bool.false_eq_true,ite_true,ite_false,bind_ok]
         rw [← bit]; rfl)

#print axioms read

/-- `set_weak` changes the record that the reference writes to the one that it
writes for the other strength. `x` is the first four bytes of the record. -/
theorem strength (f : ImportFormat) (place : Nat) (i : Import) {n v : Nat} {l : List (Nat × Nat)}
    (fields : importFields (kind f) place i = .ok ((n,v) :: l)) (x : Std.U32) (is : x.val = v % 2 ^ 32) (weak : Bool) :
    ∃ y, set_weak f x weak = ok y ∧
      importFields (kind f) place { i with optional := weak } = .ok ((n,y.val + 2 ^ 32 * (v / 2 ^ 32)) :: l) := by
  have small : weak.toNat < 2 := by cases weak <;> decide
  have old : i.optional.toNat < 2 := by cases i.optional <;> decide
  have clear (k : Nat) (h : k < 32) :
      (x.bv &&& ~~~(1#32 <<< k)).toNat + 2 ^ k * (x.val / 2 ^ k % 2) = x.val := by
    have e := OrFields.cut x.bv (1#32 <<< k)
    rw [single x.bv k h] at e; exact e
  have put (k : Nat) (h : k < 32) :
      (x.bv ||| 1#32 <<< k).toNat + 2 ^ k * (x.val / 2 ^ k % 2) = x.val + 2 ^ k := by
    have same : x.bv ||| 1#32 <<< k = x.bv &&& ~~~(1#32 <<< k) ||| 1#32 <<< k := by
      ext j hj; simp only [BitVec.getElem_or,BitVec.getElem_and,BitVec.getElem_not]
      cases x.bv[j] <;> cases (1#32 <<< k)[j] <;> rfl
    rw [same,OrFields.refill _ _ _ (BitVec.and_self ..),at_ k h]
    have := clear k h
    omega
  have both (k : Nat) (h : k < 32) : ∃ y : Std.U32, (∀ (f : ImportFormat), (k = if f = .Wide then 16 else 8) →
      set_weak f x weak = ok y) ∧ y.val + 2 ^ k * (x.val / 2 ^ k % 2) = x.val + 2 ^ k * weak.toNat := by
    cases weak with
    | true =>
      refine ⟨⟨x.bv ||| 1#32 <<< k⟩,?_,by rw [Bool.toNat_true,Nat.mul_one]; exact put k h⟩
      intro f is
      cases f <;> simp only [reduceCtorEq,ite_true,ite_false] at is <;> subst is <;> straight [set_weak,weak_bit] <;>
        simp only [Bool.false_eq_true,ite_true,ite_false,bind_ok] <;> rfl
    | false =>
      refine ⟨⟨x.bv &&& ~~~(1#32 <<< k)⟩,?_,by rw [Bool.toNat_false,Nat.mul_zero]; exact clear k h⟩
      intro f is
      cases f <;> simp only [reduceCtorEq,ite_true,ite_false] at is <;> subst is <;> straight [set_weak,weak_bit] <;>
        simp only [Bool.false_eq_true,ite_true,ite_false,bind_ok] <;> rfl
  cases f with
  | Plain =>
    obtain ⟨y,run,sum⟩ := both 8 (by decide)
    refine ⟨y,run _ rfl,?_⟩
    simp only [kind,importFields,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,Bool.and_eq_true,
      decide_eq_true_eq,fits_cons,fits_nil,and_true,List.cons.injEq,Prod.mk.injEq] at fields ⊢
    obtain ⟨o,ho,_,⟨⟨so,sw,sn⟩,none_⟩,⟨rfl,e⟩,rfl⟩ := fields
    refine ⟨o,ho,(),⟨⟨so,small,sn⟩,none_⟩,⟨rfl,?_⟩,rfl⟩
    simp only [pack] at e ⊢
    omega
  | Addend =>
    obtain ⟨y,run,sum⟩ := both 8 (by decide)
    refine ⟨y,run _ rfl,?_⟩
    simp only [kind,importFields,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,Bool.and_eq_true,
      decide_eq_true_eq,fits_cons,fits_nil,and_true,List.cons.injEq,Prod.mk.injEq] at fields ⊢
    obtain ⟨o,ho,_,⟨⟨so,sw,sn⟩,far⟩,⟨rfl,e⟩,rfl⟩ := fields
    refine ⟨o,ho,(),⟨⟨so,small,sn⟩,far⟩,⟨rfl,?_⟩,rfl⟩
    simp only [pack] at e ⊢
    omega
  | Wide =>
    obtain ⟨y,run,sum⟩ := both 16 (by decide)
    refine ⟨y,run _ rfl,?_⟩
    simp only [kind,importFields,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,Bool.and_eq_true,
      decide_eq_true_eq,fits_cons,fits_nil,and_true,List.cons.injEq,Prod.mk.injEq] at fields ⊢
    obtain ⟨o,ho,_,⟨⟨so,sw,sz,sn⟩,far⟩,⟨rfl,e⟩,rfl⟩ := fields
    refine ⟨o,ho,(),⟨⟨so,small,sz,sn⟩,far⟩,⟨rfl,?_⟩,rfl⟩
    simp only [pack] at e ⊢
    omega

#print axioms strength

end MachoChainImports
