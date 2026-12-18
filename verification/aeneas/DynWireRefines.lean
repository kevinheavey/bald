import WireAbi
import DynWireMir

/-! The input is the full ELF64 staging record, before byte order conversion.
The result records the first rejected field or the words to be serialized. -/
open Aeneas Aeneas.Std Result bald_elf_abi
namespace Relr.Dynamic.Wire.Extracted

def record (r : Rela) : Record := ⟨r.r_offset.val,r.r_info.val,r.r_addend.val⟩

private theorem fits (x : Std.U64) (h : x.val < 2^32) :
    ∃ y : Std.U32, core.convert.num.TryFromU32U64.try_from x = ok (.Ok y) ∧
      y.val = x.val := by
  refine ⟨UScalar.cast .U32 x, ?_, ?_⟩
  · unfold core.convert.num.TryFromU32U64.try_from core.num.tryFromUScalar
    rw [ite_eq_left (show x.val ≤ UScalar.max .U32 from by scalar_tac)]
  · rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt h

theorem symbol (r : Rela) :
    ∃ y : Std.U32, r.sym = ok y ∧ y.val = Mir.sym (record r) := by
  let x : Std.U64 := ⟨r.r_info.bv.ushiftRight 32⟩
  have eq : x.val = r.r_info.val / 2^32 := by
    change (r.r_info.bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have bound : r.r_info.val < 2^64 := r.r_info.bv.isLt
  obtain ⟨y,h,v⟩ := fits x (by omega)
  refine ⟨y,?_,v.trans eq⟩
  have shift : r.r_info >>> 32#i32 = ok x := by rfl
  simp only [Rela.sym,shift,bind_ok,h,core.result.Result.expect]

theorem kind (r : Rela) :
    ∃ y : Std.U32, r.rtype = ok y ∧ y.val = Mir.kind (record r) := by
  let x := r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX
  have eq : x.val = r.r_info.val % 2^32 := by
    change (r.r_info.val &&& (2^32-1)) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨y,h,v⟩ := fits x (by omega)
  refine ⟨y,?_,v.trans eq⟩
  unfold x at h
  simp only [Rela.rtype,lift,bind_ok,h,core.result.Result.expect]

theorem site (r : Rela) (field : Str) :
    if r.r_offset.val < 2^32 then
      ∃ y : Std.U32, elf32_u32 r.r_offset field = ok (.Ok y) ∧ y.val = r.r_offset.val
    else elf32_u32 r.r_offset field = ok (.Err ⟨field⟩) := by
  unfold elf32_u32
  split
  · rename_i h
    obtain ⟨y,e,v⟩ := fits _ h
    exact ⟨y,by rw [e,bind_ok]; rfl,v⟩
  · rename_i h
    unfold core.convert.num.TryFromU32U64.try_from core.num.tryFromUScalar
    rw [ite_eq_right (show ¬ r.r_offset.val ≤ UScalar.max .U32 from by scalar_tac),bind_ok]
    change (do let e ← Elf32RangeError.new field; ok (core.result.Result.Err (T := Std.U32) e)) = _
    exact bind_ok _ (fun e => ok (core.result.Result.Err e))

abbrev rel := Rel32.Insts.CoreConvertTryFromShared0RelaElf32RangeError.try_from
abbrev rela := Rela32.Insts.CoreConvertTryFromShared0RelaElf32RangeError.try_from

private theorem packed (x y : Std.U32) (h : x.val ≤ 16777215) :
    ∃ z : Std.U32, x <<< 8#i32 = ok z ∧ (z ||| y).val = (x.val <<< 8 ||| y.val) := by
  refine ⟨⟨x.bv.shiftLeft 8⟩,rfl,?_⟩
  change (((x.bv <<< 8) ||| y.bv).toNat) = _
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt]
  · rfl
  · change x.val <<< 8 < 2^32
    rw [Nat.shiftLeft_eq]
    omega

def fieldName : Issue → Str
  | .symbol => toStr "relocation symbol index"
  | .kind => toStr "relocation type"
  | .offset => toStr "relocation offset"
  | .addend => toStr "relocation addend"
  | .capacity | .cursor => toStr ""

def matchesWire {T : Type} (m : Result (core.result.Result T Elf32RangeError))
    (words : T → List Nat) (t : Abi.Target) (r : Rela) : Prop :=
  match Mir.issue t (record r) with
  | some i => m = ok (.Err ⟨fieldName i⟩)
  | none => ∃ x, m = ok (.Ok x) ∧ words x = Mir.words t (record r)

theorem narrowRel (t : Abi.Target) (w : t.width = 4) (k : t.rel = true) (r : Rela) :
    matchesWire (rel r) (fun x => [x.r_offset.val,x.r_info.val]) t r := by
  obtain ⟨a,ha,ea⟩ := symbol r
  obtain ⟨b,hb,eb⟩ := kind r
  have ca : (a > 16777215#u32) ↔ Mir.sym (record r) > 16777215 := by
    rw [← ea]
    rfl
  have cb : (b > 255#u32) ↔ Mir.kind (record r) > 255 := by
    rw [← eb]
    rfl
  simp only [matchesWire,rel,Rel32.Insts.CoreConvertTryFromShared0RelaElf32RangeError.try_from,
    Mir.issue,w,k,Mir.words,ha,hb,bind_ok,ca,cb,bne_self_eq_false,Bool.not_true,
    Bool.false_and,Bool.false_eq_true,ite_false,ite_true]
  by_cases sm : Mir.sym (record r) > 16777215
  · simp only [sm,ite_true,Elf32RangeError.new,bind_ok,fieldName]
  simp only [sm,ite_false]
  by_cases ty : Mir.kind (record r) > 255
  · simp only [ty,ite_true,Elf32RangeError.new,bind_ok,fieldName]
  simp only [ty,ite_false]
  have check := site r (toStr "relocation offset")
  split at check
  · rename_i lo
    obtain ⟨v,hv,ev⟩ := check
    obtain ⟨z,hz,ez⟩ := packed a b (by omega)
    have le : ¬ (record r).site ≥ 2^32 := Nat.not_le.mpr lo
    simp only [hv,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,hz,lift,le,ite_false]
    exact ⟨⟨v,z ||| b⟩,rfl,by simp only [ev,ez,ea,eb]; rfl⟩
  · rename_i hi
    have le : (record r).site ≥ 2^32 := Nat.le_of_not_lt hi
    simp only [check,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,le,ite_true,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      fieldName]
    exact bind_ok _ (fun e => ok (core.result.Result.Err e))

private theorem interval (x : Std.I64) :
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdI64
      core.cmp.PartialOrdI64 core.cmp.PartialOrdI64
      ⟨core.convert.num.FromI64I32.from core.num.I32.MIN,
        core.convert.num.FromI64U32.from core.num.U32.MAX,false⟩ x =
      ok (decide (-(2^31) ≤ x.val ∧ x.val ≤ 2^32 - 1)) := by
  unfold core.ops.range.RangeInclusive.contains
  change Aeneas.Std.bind (ok (decide (-(2^31) ≤ x.val))) (fun b =>
    if !b then ok false else ok (decide (x.val ≤ 2^32-1))) = _
  rw [bind_ok]
  rw [Bool.decide_and]
  cases decide (-(2^31) ≤ x.val) <;> simp

private theorem addend (x : Std.I64) :
    (IScalar.cast .I32 x).bv.toNat = (x.val % 2^32).toNat := by
  rw [IScalar.cast_bv_eq, BitVec.toNat_signExtend, BitVec.toNat_setWidth]
  change x.bv.toNat % 2^32 + (if x.bv.msb then 2^32-2^64 else 0) = (x.bv.toInt % 2^32).toNat
  rw [BitVec.toInt_eq_msb_cond]
  change _ = ((if x.bv.msb then (x.bv.toNat : Int) - 2^64 else (x.bv.toNat : Int)) % 2^32).toNat
  split <;> omega

private theorem extendIssue (t : Abi.Target) (w : t.width = 4) (k : t.rel = false) (r : Record) :
    Mir.issue t r =
      match Mir.issue {t with rel := true} r with
      | some i => some i
      | none => if -(2^31) ≤ r.addend ∧ r.addend ≤ 2^32 - 1 then none else some .addend := by
  simp [Mir.issue,w,k]
  split_ifs <;> first | rfl | omega

theorem narrowRela (t : Abi.Target) (w : t.width = 4) (k : t.rel = false) (r : Rela) :
    matchesWire (rela r) (fun x => [x.r_offset.val,x.r_info.val,x.r_addend.bv.toNat]) t r := by
  have base := narrowRel {t with rel := true} w rfl r
  unfold matchesWire at base ⊢
  rw [extendIssue _ w k]
  unfold rela Rela32.Insts.CoreConvertTryFromShared0RelaElf32RangeError.try_from
  cases h : Mir.issue {t with rel := true} (record r) with
  | some i =>
    rw [h] at base
    simp only [base,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact bind_ok _ (fun e => ok (core.result.Result.Err e))
  | none =>
    rw [h] at base
    obtain ⟨v,got,vals⟩ := base
    simp only [Mir.words,w,bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true,
      List.cons.injEq,and_true] at vals
    unfold rel at got
    simp only [got,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,lift,
      core.ops.range.RangeInclusive.new,interval,decide_eq_true_eq]
    by_cases good : -(2^31) ≤ r.r_addend.val ∧ r.r_addend.val ≤ 2^32-1
    · simp only [record,good,Mir.words,w,k,bne_self_eq_false,Bool.false_eq_true,ite_false]
      exact ⟨⟨v.r_offset,v.r_info,IScalar.cast .I32 r.r_addend⟩,rfl,
        by rw [addend,vals.1,vals.2];rfl⟩
    · simp only [record,good,ite_false,Elf32RangeError.new,bind_ok,fieldName]

#print axioms narrowRel
#print axioms narrowRela

end Relr.Dynamic.Wire.Extracted
