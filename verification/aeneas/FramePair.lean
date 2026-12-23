import MachoEhPrune
import Straight

/-! Synthetic frame relocations: ordinals that fit their field, the atom that holds a target, and the packed pair. -/
open Aeneas Aeneas.Std Result
namespace bald_macho_eh_prune
set_option linter.unusedSimpArgs false

/-- The gate accepts exactly the section counts that a 24-bit ordinal can number. -/
theorem check_ordinals_iff (count : Std.Usize) : ∃ r, implicit.check_ordinals count = ok r ∧
    (r = .Ok () ↔ count.val < 2 ^ 24) := by
  unfold implicit.check_ordinals
  split
  · exact ⟨_,rfl,by simp only [reduceCtorEq,false_iff]; scalar_tac⟩
  · exact ⟨_,rfl,by simp only [true_iff]; scalar_tac⟩

/-- An index has an ordinal exactly when it fits, and the ordinal is one more than the index. -/
theorem section_ordinal (index : Std.Usize) : ∃ o, implicit.Ordinal.section index = ok o ∧
    ∀ n : Std.U32, o = some n ↔ index.val + 1 < 2 ^ 24 ∧ n.val = index.val + 1 := by
  unfold implicit.Ordinal.section
  by_cases h : index.val < 16777215
  · have small : (UScalar.cast .U32 index).val = index.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U32_numBits_eq]; omega)
    obtain ⟨z,run,wrapped,value⟩ := Straight.plus32 (UScalar.cast .U32 index) 1#u32 (by scalar_tac)
    refine ⟨some z,?_,fun n => ?_⟩
    · have h' : decide (index < 16777215#usize) = true := by simpa using h
      simp only [h',core.bool.Bool.then,lift,bind_ok,bind_tc_ok,run,wrapped,decide_true,ite_true,
        implicit.Ordinal.section.closure.Insts.CoreOpsFunctionFnOnceTupleOrdinal.call_once]
    · rw [Option.some.injEq,UScalar.eq_equiv,value,small]
      simp only [UScalar.ofNatCore_val_eq]
      omega
  · refine ⟨none,?_,fun n => by simp only [reduceCtorEq,false_iff]; omega⟩
    have h' : decide (index < 16777215#usize) = false := by simpa using h
    simp only [h',core.bool.Bool.then,Bool.false_eq_true,ite_false]

abbrev Atom := Std.U64 × Std.U64 × implicit.Ordinal

/-- In a table of ranges in order and apart, the lookup finds exactly the range that holds the target. -/
theorem containing_exact (ranges : Slice Atom) (target : Std.U64)
    (ordered : ranges.val.Pairwise fun a b => a.2.1.val ≤ b.1.val) (nonempty : ∀ a ∈ ranges.val, a.1.val < a.2.1.val) :
    ∃ o, implicit.containing ranges target = ok o ∧
      ∀ n, o = some n ↔ ∃ a ∈ ranges.val, a.1.val ≤ target.val ∧ target.val < a.2.1.val ∧ a.2.2 = n := by
  let l := ranges.val
  let cut := l.findIdx fun a => decide (target.val < a.1.val)
  have within : cut ≤ l.length := List.findIdx_le_length
  have apart (i j : Nat) (lt : i < j) (hj : j < l.length) : (l[i]'(lt.trans hj)).2.1.val ≤ l[j].1.val :=
    List.pairwise_iff_getElem.mp ordered i j (lt.trans hj) hj lt
  have inside (i : Nat) (hi : i < l.length) : l[i].1.val < l[i].2.1.val := nonempty _ (List.getElem_mem hi)
  have before (i : Nat) (hi : i < l.length) (lt : i < cut) : l[i].1.val ≤ target.val := by
    have := List.not_of_lt_findIdx lt
    simpa using this
  have after (i : Nat) (hi : i < l.length) (ge : cut ≤ i) : target.val < l[i].1.val := by
    have first : target.val < (l[cut]'(by omega)).1.val := by
      simpa using List.findIdx_getElem (p := fun a : Atom => decide (target.val < a.1.val)) (w := by omega)
    rcases Nat.eq_or_lt_of_le ge with rfl | lt
    · exact first
    · have := apart cut i lt hi
      have := inside cut (by omega)
      omega
  obtain ⟨at_,run,pos⟩ := Straight.result (core.slice.Slice.partition_point.spec
    implicit.containing.closure.Insts.CoreOpsFunctionFnMutTupleShared2TupleU64U64OrdinalBool ranges target cut within
    (fun i hi => by
      change ok (decide (_ ≤ _),target) = _
      rw [Result.ok.injEq,Prod.mk.injEq]
      refine ⟨decide_eq_decide.mpr ⟨fun h => ?_,fun h => before i hi h⟩,rfl⟩
      by_contra no
      have := after i hi (by omega)
      have : l[i].1.val ≤ target.val := h
      omega))
  unfold implicit.containing
  rw [run]
  -- Only the last range that starts at or before the target can hold it.
  have lone (i : Nat) (hi : i < l.length) (lo : l[i].1.val ≤ target.val) (up : target.val < l[i].2.1.val) :
      i + 1 = cut := by
    have : i < cut := by
      by_contra no
      have := after i hi (by omega)
      omega
    by_contra no
    have := apart i (i+1) (by omega) (by omega)
    have := before (i+1) (by omega) (by omega)
    omega
  by_cases zero : cut = 0
  · refine ⟨none,?_,fun n => ?_⟩
    · have : Usize.checked_sub at_ 1#usize = none := by
        have := Usize.checked_sub_bv_spec at_ 1#usize
        split at this
        · scalar_tac
        · assumption
      simp [lift,this,core.option.Try.branch,core.option.FromResidual.from_residual]
    · simp only [reduceCtorEq,false_iff]
      rintro ⟨a,m,lo,up,-⟩
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem m
      have := lone i hi lo up
      omega
  · have bound : cut - 1 < l.length := by omega
    obtain ⟨p,sub,value⟩ : ∃ p, Usize.checked_sub at_ 1#usize = some p ∧ p.val = cut - 1 := by
      have := Usize.checked_sub_bv_spec at_ 1#usize
      split at this
      · rename_i p eq
        exact ⟨p,eq,by scalar_tac⟩
      · scalar_tac
    have look : ranges.val[p.val]? = some l[cut-1] := by rw [value]; exact List.getElem?_eq_getElem bound
    refine ⟨if target.val < l[cut-1].2.1.val then some l[cut-1].2.2 else none,?_,fun n => ?_⟩
    · simp only [lift,bind_ok,bind_tc_ok,sub,core.option.Try.branch,core.slice.Slice.get,
        core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,look,core.bool.Bool.then_some]
      rcases l[cut-1] with ⟨_,_,_⟩
      simp only [uncurry,decide_eq_true_eq,UScalar.lt_equiv]
    · constructor
      · intro h
        split at h
        · rename_i up
          exact ⟨_,List.getElem_mem bound,before _ bound (by omega),up,Option.some.inj h⟩
        · cases h
      · rintro ⟨a,m,lo,up,rfl⟩
        obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem m
        have := lone i hi lo up
        obtain rfl : i = cut - 1 := by omega
        exact ite_eq_left up

/-- The width that a pointer encoding gives, as the exponent in a relocation. -/
def lengthOf (encoding : Std.U8) : Option Nat :=
  match encoding.val % 16 with
  | 0 | 4 | 12 => some 3
  | 3 | 11 => some 2
  | _ => none

def exponent : implicit.Field → Nat
  | .Signed64 => 3
  | _ => 2

theorem decode_exact (encoding : Std.U8) : ∃ f, implicit.Field.decode encoding = ok f ∧
    f.map exponent = lengthOf encoding := by
  have low : (encoding &&& 15#u8).val = encoding.val % 16 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 4
  unfold implicit.Field.decode
  simp only [lift,bind_ok,bind_tc_ok]
  split
  case h_6 n0 n4 n12 n3 n11 =>
    refine ⟨_,rfl,?_⟩
    have ne (x : Std.U8) (h : encoding &&& 15#u8 ≠ x) : encoding.val % 16 ≠ x.val :=
      fun e => h (UScalar.eq_of_val_eq (low.trans e))
    have : encoding.val % 16 ≠ 0 := ne 0#u8 n0
    have : encoding.val % 16 ≠ 4 := ne 4#u8 n4
    have : encoding.val % 16 ≠ 12 := ne 12#u8 n12
    have : encoding.val % 16 ≠ 3 := ne 3#u8 n3
    have : encoding.val % 16 ≠ 11 := ne 11#u8 n11
    unfold lengthOf
    split <;> first | contradiction | rfl
  all_goals
    rename_i h
    rw [h] at low
    refine ⟨_,rfl,?_⟩
    unfold lengthOf
    rw [← low]
    rfl

private theorem zeros (b k : Nat) (is : ∀ n, n = 32 ∨ n = 64 → ((BitVec.ofNat n b).ctz.setWidth 32).toNat = k)
    (x : Std.Usize) (h : x.val = b) : (core.num.Usize.trailing_zeros x).val = k := by
  have eq : x.bv = BitVec.ofNat _ b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,← h]
    exact (Nat.mod_eq_of_lt x.hBounds).symm
  change (x.bv.ctz.setWidth 32).toNat = k
  rw [eq]
  exact is _ System.Platform.numBits_eq

private theorem packed (k e n : Nat) (hk : k < 16) (he : e < 8) (hn : n < 2 ^ 24) :
    (BitVec.ofNat 32 k <<< 28 ||| BitVec.ofNat 32 e <<< 25 ||| BitVec.ofNat 32 n).toNat = k * 2 ^ 28 + e * 2 ^ 25 + n := by
  have one : k * 2 ^ 28 ||| e * 2 ^ 25 = k * 2 ^ 28 + e * 2 ^ 25 := by
    rw [Nat.mul_comm k]; exact (Nat.two_pow_add_eq_or_of_lt (by omega) k).symm
  have two : k * 2 ^ 28 + e * 2 ^ 25 ||| n = k * 2 ^ 28 + e * 2 ^ 25 + n := by
    rw [show k * 2 ^ 28 + e * 2 ^ 25 = 2 ^ 25 * (k * 8 + e) by omega]
    exact (Nat.two_pow_add_eq_or_of_lt (by omega) _).symm
  simp only [BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),Nat.mod_eq_of_lt (by omega : e < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : k * 2 ^ 28 < 2 ^ 32),Nat.mod_eq_of_lt (by omega : e * 2 ^ 25 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),one,two]

/-- Both relocations keep the address, the ordinals and the width, and only the first one subtracts. -/
theorem pair_exact (field : implicit.Field) (address : Std.I32) (kind : Std.U32) (own target : implicit.Ordinal)
    (k : kind.val < 16) (o : own.val < 2 ^ 24) (t : target.val < 2 ^ 24) :
    ∃ p, implicit.Field.pair field address kind own target = ok p ∧
      ∃ a b, p.val = [a,b] ∧ a.r_address = address ∧ b.r_address = address ∧
        a.r_info.val = kind.val * 2 ^ 28 + exponent field * 2 ^ 25 + own.val ∧
        b.r_info.val = exponent field * 2 ^ 25 + target.val := by
  have relocation (kind : Std.U32) (n : implicit.Ordinal) (k : kind.val < 16) (small : n.val < 2 ^ 24) :
      ∃ r, implicit.Field.relocation field address kind n = ok r ∧ r.r_address = address ∧
        r.r_info.val = kind.val * 2 ^ 28 + exponent field * 2 ^ 25 + n.val := by
    obtain ⟨w,run,power⟩ : ∃ w, implicit.Field.width field = ok w ∧
        (core.num.Usize.trailing_zeros w).val = exponent field := by
      have four : (core.num.Usize.trailing_zeros 4#usize).val = 2 :=
        zeros 4 2 (by rintro _ (rfl | rfl) <;> decide +kernel) _ rfl
      have eight : (core.num.Usize.trailing_zeros 8#usize).val = 3 :=
        zeros 8 3 (by rintro _ (rfl | rfl) <;> decide +kernel) _ rfl
      cases field
      · exact ⟨_,rfl,four⟩
      · exact ⟨_,rfl,four⟩
      · exact ⟨_,rfl,eight⟩
    have small_ : exponent field < 8 := by cases field <;> decide
    unfold implicit.Field.relocation
    simp only [run,lift,bind_ok,bind_tc_ok,Straight.shl kind 28#i32 (by decide),
      Straight.shl (core.num.Usize.trailing_zeros w) 25#i32 (by decide),Straight.shlU32 kind 28#i32 (by decide),
      Straight.shlU32 (core.num.Usize.trailing_zeros w) 25#i32 (by decide)]
    refine ⟨_,rfl,rfl,?_⟩
    have join (a b c : Std.U32) : ((⟨a.bv <<< 28⟩ : Std.U32) ||| ⟨b.bv <<< 25⟩ ||| c).val =
        (BitVec.ofNat 32 a.val <<< 28 ||| BitVec.ofNat 32 b.val <<< 25 ||| BitVec.ofNat 32 c.val).toNat := by
      have asBits (x : Std.U32) : BitVec.ofNat 32 x.val = x.bv := by simp
      rw [asBits a,asBits b,asBits c]
      rfl
    have at28 : (28#i32).toNat = 28 := rfl
    have at25 : (25#i32).toNat = 25 := rfl
    simp only [at28,at25]
    rw [join,power]
    exact packed _ _ _ k small_ small
  obtain ⟨a,runA,addressA,infoA⟩ := relocation kind own k o
  obtain ⟨b,runB,addressB,infoB⟩ := relocation implicit.UNSIGNED target (by simp [implicit.UNSIGNED]) t
  unfold implicit.Field.pair
  simp only [runA,runB,bind_ok,bind_tc_ok]
  exact ⟨_,rfl,a,b,rfl,addressA,addressB,infoA,by rw [infoB]; simp [implicit.UNSIGNED]⟩

theorem subtractor_kind (cpu : Std.I32) : ∃ k, implicit.subtractor cpu = ok k ∧
    k.val = if cpu.val = 0x1000007 then 5 else 1 := by
  unfold implicit.subtractor
  by_cases h : cpu = bald_macho_types.CPU_TYPE_X86_64
  · refine ⟨5#u32,by simp [ite_eq_left h,bald_macho_types.X86_64_RELOC_SUBTRACTOR]; rfl,?_⟩
    rw [h,bald_macho_types.CPU_TYPE_X86_64]; rfl
  · refine ⟨1#u32,by simp [ite_eq_right h,bald_macho_types.ARM64_RELOC_SUBTRACTOR]; rfl,?_⟩
    have : cpu.val ≠ 0x1000007 := fun eq => h (by rw [bald_macho_types.CPU_TYPE_X86_64]; exact IScalar.eq_of_val_eq eq)
    rw [ite_eq_right this]; rfl

#print axioms check_ordinals_iff
#print axioms section_ordinal
#print axioms containing_exact
#print axioms decode_exact
#print axioms pair_exact
#print axioms subtractor_kind
end bald_macho_eh_prune
