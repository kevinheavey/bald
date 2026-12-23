import WasmFieldWrite
import WasmIncrState

/-! An incremental link stores the new place of a function in data with the
bytes that the reference puts in a function offset's field. -/
open Aeneas Aeneas.Std Result bald_wasm_incr_state
namespace WasmOffsetPatch

/-- The relocation type of a field: FUNCTION_OFFSET_I32 or _I64. -/
def kind : offsets.Width → Nat
  | .I32 => 8
  | .I64 => 22

/-- `body` and `base` are the starts of the function and of the code section's contents. -/
def number (p : offsets.PatchField) (body base : Std.U64) : Int := (body.val : Int) - base.val + p.delta.val

private theorem vec (s : Slice Std.U8) : ∃ v, alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok v ∧ v.val = s.val := by
  obtain ⟨v,run,same⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl))
  exact ⟨v,run,by rw [same]; rfl⟩

private theorem signed (d : Std.I64) : (core.convert.num.FromI128I64.from d).val = d.val :=
  BitVec.toInt_signExtend_of_le (by decide)

private theorem unsigned (d : Std.U64) : (core.convert.num.FromI128U64.from d).val = d.val := by
  have small : d.val < 2^64 := d.hBounds
  have e : (core.convert.num.FromI128U64.from d).val = (d.bv.setWidth 128).toInt := rfl
  have n : (d.bv.setWidth 128).toNat = d.val := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (show d.val < 2^128 by omega)
  rw [e,BitVec.toInt_eq_toNat_of_lt (by rw [n]; omega),n]

private theorem plus (x y : Std.I128) (lo : -2 ^ 127 ≤ x.val + y.val) (hi : x.val + y.val < 2 ^ 127) : ∃ z, x + y = ok z ∧
    Std.I128.wrapping_add x y = z ∧ z.val = x.val + y.val := by
  have lo' : IScalar.min .I128 ≤ x.val + y.val := by rw [IScalar.min]; exact lo
  have hi' : x.val + y.val ≤ IScalar.max .I128 := by rw [IScalar.max]; change _ ≤ (2 : Int) ^ 127 - 1; omega
  obtain ⟨z,run,v⟩ := Straight.result (IScalar.add_spec lo' hi')
  have made := Straight.addI x y lo' hi'
  rw [run] at made
  have made : z = ⟨x.bv + y.bv⟩ := by simpa using made
  exact ⟨z,run,made.symm,v⟩

private def failed : anyhow.Error := ()

private theorem kept (v : Std.U64) : core.result.Result.map_err
    offsets.PatchField.value.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError (.Ok v) () = ok (.Ok v) := rfl

private theorem mapped : core.result.Result.map_err (T := Std.U64)
    offsets.PatchField.value.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError (.Err ()) () = ok (.Err failed) := by
  unfold core.result.Result.map_err
  exact Straight.pass rfl _

private theorem error (a : core.fmt.Arguments) : anyhow.__private.format_err a = ok failed := rfl

private theorem missing {T C} (i : core.fmt.Display C) (c : C) :
    core.option.Option.Insts.AnyhowContextTNever.context (T := T) i none c = ok (.Err failed) := rfl

private theorem found {T C} (i : core.fmt.Display C) (c : C) (x : T) :
    core.option.Option.Insts.AnyhowContextTNever.context i (some x) c = ok (.Ok x) := rfl

/-- Unfold what `?` and `ensure!` become. -/
macro "steps" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [offsets.PatchField.value,lift,bind_ok,missing,found,
    core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    kept,mapped,error,anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool,Bool.Insts.Anyhow__privateNotBool.not,
    core.fmt.Arguments.from_str,core.convert.FromSame,
    core.convert.FromSame.from,decide_true,decide_false,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_true,ite_false,$ts,*])

private theorem fits32 {n : Int} : WasmLink.Rule.fits ⟨.position,WasmLink.u32,.exact,[.func],true⟩ false n = decide (0 ≤ n ∧ n < 2^32) := by
  simp only [WasmLink.Rule.fits,WasmLink.u32,WasmLink.Field.number,WasmLink.wrap,WasmLink.Field.bits,
    Bool.false_eq_true,false_and,ite_false,decide_eq_decide]
  omega

private theorem fits64 {n : Int} : WasmLink.Rule.fits ⟨.position,WasmLink.u64,.exact,[.func],true⟩ false n = decide (0 ≤ n ∧ n < 2^64) := by
  simp only [WasmLink.Rule.fits,WasmLink.u64,WasmLink.Field.number,WasmLink.wrap,WasmLink.Field.bits,
    Bool.false_eq_true,false_and,ite_false,ite_true,decide_eq_decide]
  omega

private theorem top : (core.convert.num.FromU64U32.from core.num.U32.MAX).val = 2^32 - 1 := by rfl

theorem value_ok (p : offsets.PatchField) (body base : Std.U64) :
    ∃ r w, WasmLink.rule (kind p.width) = some r ∧ offsets.PatchField.value p body base = ok w ∧
      match w with
      | .Ok v => base.val ≤ body.val ∧ r.fits false (number p body base) = true ∧
          WasmField.bytes v.val = r.field.encode (number p body base)
      | .Err _ => body.val < base.val ∨ r.fits false (number p body base) = false := by
  have bb : body.val < 2^64 := body.hBounds
  have dl : -2^63 ≤ p.delta.val := by have := p.delta.hBounds; scalar_tac
  have du : p.delta.val < 2^63 := by have := p.delta.hBounds; scalar_tac
  have rule : ∃ r, WasmLink.rule (kind p.width) = some r := by cases p.width <;> exact ⟨_,rfl⟩
  obtain ⟨r,known⟩ := rule
  refine ⟨r,?_⟩
  have sub := U64.checked_sub_bv_spec body base
  cases first : U64.checked_sub body base with
  | none =>
    rw [first] at sub
    refine ⟨.Err failed,known,?_,.inl sub⟩
    steps [first]
    exact Straight.pass rfl _
  | some d =>
    rw [first] at sub
    obtain ⟨le,dist,-⟩ := sub
    have wide : (d.val : Int) = body.val - base.val := by omega
    obtain ⟨sum,add,wraps,total⟩ := plus (core.convert.num.FromI128U64.from d) (core.convert.num.FromI128I64.from p.delta)
      (by rw [unsigned,signed]; omega) (by rw [unsigned,signed]; omega)
    replace total : sum.val = number p body base := by rw [total,unsigned,signed,wide]; rfl
    obtain ⟨o,cut,fit,past⟩ := Straight.result (core.convert.num.TryFromU64I128.try_from.step_spec sum)
    have most : (Std.U64.max : Int) = 2^64 - 1 := by simp [Std.U64.max,Std.U64.numBits]
    by_cases ok64 : 0 ≤ number p body base ∧ number p body base < 2^64
    · obtain ⟨v,rfl,same⟩ := fit (by omega)
      replace same : (v.val : Int) = number p body base := by omega
      cases w : p.width with
      | I32 =>
        rw [w] at known
        cases known
        by_cases ok32 : v.val < 2^32
        · obtain ⟨out,copy,data⟩ := vec (Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 v)))
          have small : v ≤ core.convert.num.FromU64U32.from core.num.U32.MAX := by
            change v.val ≤ (core.convert.num.FromU64U32.from core.num.U32.MAX).val
            rw [top]; omega
          refine ⟨.Ok out,rfl,?_,le,by rw [fits32]; simp; omega,by rw [data,WasmField.bytes32 v ok32 false,same]; rfl⟩
          steps [first,add,wraps,cut,copy,small,w]
        · have large : ¬ v ≤ core.convert.num.FromU64U32.from core.num.U32.MAX := by
            change ¬ v.val ≤ (core.convert.num.FromU64U32.from core.num.U32.MAX).val
            rw [top]; omega
          refine ⟨.Err failed,rfl,?_,.inr (by rw [fits32]; simp; omega)⟩
          steps [first,add,wraps,cut,large,w]
          exact Straight.pass rfl _
      | I64 =>
        rw [w] at known
        cases known
        obtain ⟨out,copy,data⟩ := vec (Array.to_slice (core.num.U64.to_le_bytes v))
        refine ⟨.Ok out,rfl,?_,le,by rw [fits64]; simp; omega,by rw [data,WasmField.bytes64 v false,same]; rfl⟩
        steps [first,add,wraps,cut,copy,w]
    · have gone := past (by omega)
      subst gone
      refine ⟨.Err failed,known,?_,.inr ?_⟩
      · steps [first,add,wraps,cut]
        exact Straight.pass rfl _
      · cases w : p.width <;> rw [w] at known <;> cases known
        · rw [fits32]; exact decide_eq_false fun h => ok64 ⟨h.1,h.2.trans (by decide)⟩
        · rw [fits64]; exact decide_eq_false ok64

#print axioms value_ok

end WasmOffsetPatch
