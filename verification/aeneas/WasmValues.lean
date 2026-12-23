import LebPut
import WasmValueTypes
import WasmLinkTablesTypes

/-! Bald packs a value type into 32 bits. `value` says which type of the
reference such a number stands for, and the writers append the reference's
encoding of it. -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result bald_wasm_value_types LinkBytes
open WasmLink (ValType GlobalType)
namespace WasmValues

/-- The signed heap type above bit 9. -/
def heap (ty : Std.U32) : Int := (ty.val / 512 : Nat) - 64

/-- The reference's type for a packed one. -/
def value (ty : Std.U32) : ValType :=
  match ty.val % 256 with
  | 0x7f => .i32
  | 0x7e => .i64
  | 0x7d => .f32
  | 0x7c => .f64
  | 0x7b => .v128
  | 0x63 => .ref true (heap ty)
  | 0x64 => .ref false (heap ty)
  | c => .ref true ((c : Int) - 128)

/-- What the reader makes: a one-byte type, or a reference with its heap
type. A nullable reference to an abstract type is always the one byte. -/
def Packed (ty : Std.U32) : Prop :=
  (0x7b ≤ ty.val % 256 ∧ ty.val % 256 ≤ 0x7f) ∨ (0x69 ≤ ty.val % 256 ∧ ty.val % 256 ≤ 0x74) ∨
    (ty.val % 256 = 0x63 ∧ 0 ≤ heap ty) ∨
    (ty.val % 256 = 0x64 ∧ (0 ≤ heap ty ∨ -23 ≤ heap ty ∧ heap ty ≤ -12))

/-- Bit 8 says whether a global is mutable. -/
def global (ty : Std.U32) : GlobalType := ⟨value ty,ty.val / 256 % 2 = 1⟩

theorem low (ty : Std.U32) : (UScalar.cast .U8 ty).val = ty.val % 256 := by
  rw [UScalar.cast_val_eq]; rfl

private theorem shifted (ty : Std.U32) (n : Nat) : (⟨ty.bv >>> n⟩ : Std.U32).val = ty.val / 2 ^ n := by
  rw [← Nat.shiftRight_eq_div_pow]
  exact BitVec.toNat_ushiftRight ty.bv n

private theorem widened (x : Std.U32) : (core.convert.num.FromI64U32.from x).val = x.val := by
  simp [core.convert.num.FromI64U32.from]

/-- Whether the opcode is one of the two that a heap type follows. -/
private theorem is_ref (ty : Std.U32) :
    (match UScalar.cast .U8 ty with
      | 99#uscalar => ok true
      | 100#uscalar => ok true
      | _ => ok false : Result Bool) = ok (decide (ty.val % 256 = 99 ∨ ty.val % 256 = 100)) := by
  rw [← low]
  split
  · next h => rw [h]; rfl
  · next h => rw [h]; rfl
  · next a b =>
    exact congrArg ok (decide_eq_false (by
      rintro (h | h)
      exacts [a (UScalar.eq_of_val_eq h),b (UScalar.eq_of_val_eq h)])).symm

private theorem nine (ty : Std.U32) : (⟨ty.bv >>> 9⟩ : Std.U32).val = ty.val / 512 := shifted ty 9

private theorem less (ty : Std.U32) : ∃ z, core.convert.num.FromI64U32.from ⟨ty.bv >>> 9⟩ - 64#i64 = ok z ∧
    Std.I64.wrapping_sub (core.convert.num.FromI64U32.from ⟨ty.bv >>> 9⟩) 64#i64 = z ∧ z.val = heap ty := by
  have small : ty.val < 2 ^ 32 := by scalar_tac
  obtain ⟨z,run,wrap,sum⟩ := Straight.minusI64 (core.convert.num.FromI64U32.from ⟨ty.bv >>> 9⟩) 64#i64
    (by rw [widened,nine]; change _ ≤ _ - (64 : Int); omega) (by rw [widened,nine]; change _ - (64 : Int) < _; omega)
  exact ⟨z,run,wrap,by rw [sum,widened,nine]; rfl⟩

/-- The types of one byte. -/
private theorem put_short (ty : Std.U32)
    (h : (0x7b ≤ ty.val % 256 ∧ ty.val % 256 ≤ 0x7f) ∨ (0x69 ≤ ty.val % 256 ∧ ty.val % 256 ≤ 0x74)) :
    WasmLink.Tables.valType.put (value ty) = CoreLink.single (.ofNat (ty.val % 256)) := by
  unfold value
  generalize ty.val % 256 = op at h
  rcases h with h | h <;> obtain ⟨lo,hi⟩ := h <;> interval_cases op <;>
    simp [WasmLink.Tables.valType,CoreLink.Codec.choice,CoreLink.Codec.byte,CoreLink.Codec.const,
      WasmLink.Tables.ValType.tag]

private theorem put_long (ty : Std.U32) (h : ty.val % 256 = 0x63 ∧ 0 ≤ heap ty ∨ ty.val % 256 = 0x64) :
    WasmLink.Tables.valType.put (value ty) =
      CoreLink.single (.ofNat (ty.val % 256)) ++ CoreLink.putSigned (heap ty) := by
  unfold value
  rcases h with ⟨h,pos⟩ | h <;> rw [h]
  · have tag : WasmLink.Tables.ValType.tag (.ref true (heap ty)) = 0x63 := by
      simp only [WasmLink.Tables.ValType.tag]
      rw [ite_eq_right (by omega)]
    simp only [WasmLink.Tables.valType,CoreLink.Codec.choice,CoreLink.Codec.byte,tag]
    rfl
  · rfl

theorem heap_bound (ty : Std.U32) : heap ty < 2 ^ 23 := by
  have : ty.val < 2 ^ 32 := by scalar_tac
  unfold heap
  omega

/-- A packed value type is written as the reference writes the type it stands for. -/
theorem write_value_put (out : Buffer) (ty : Std.U32) (packed : Packed ty) :
    Puts out (WasmLink.Tables.valType.put (value ty)) (write_value out ty) := by
  have first := Puts.push out (UScalar.cast .U8 ty)
  rw [raw_ofNat _ _ (low ty)] at first
  straight [write_value]
  obtain ⟨z,run,wrap,sum⟩ := less ty
  by_cases ref : ty.val % 256 = 99 ∨ ty.val % 256 = 100
  · rw [put_long ty (by unfold Packed at packed; omega)]
    refine first.bind fun w => ?_
    have put := LebPut.write_sleb128_put w z
    rw [sum] at put
    refine put.as ?_
    refine (Straight.pass (is_ref ty) _).trans ?_
    rw [decide_eq_true ref]
    refine (ite_eq_left rfl).trans ?_
    first | exact Straight.pass run _ | (rw [← wrap]; rfl)
  · rw [put_short ty (by unfold Packed at packed; omega)]
    refine first.last fun w => (Straight.pass (is_ref ty) _).trans ?_
    rw [decide_eq_false ref]
    rfl

theorem write_global_put (out : Buffer) (ty : Std.U32) (packed : Packed ty) :
    Puts out (WasmLink.Tables.globalType.put (global ty)) (write_global out ty) := by
  refine (write_value_put out ty packed).bind fun w => ?_
  have eight : (⟨ty.bv >>> 8⟩ : Std.U32).val = ty.val / 256 := shifted ty 8
  have bit : (UScalar.cast .U8 ((⟨ty.bv >>> 8⟩ : Std.U32) &&& 1#u32)).val = ty.val / 256 % 2 := by
    rw [low,UScalar.val_and,eight]
    change (_ &&& 1) % 256 = _
    rw [Nat.and_one_is_mod]
    omega
  have put := Puts.push w (UScalar.cast .U8 ((⟨ty.bv >>> 8⟩ : Std.U32) &&& 1#u32))
  rw [raw_ofNat _ _ bit] at put
  have flag : WasmLink.Tables.mutability.put (global ty).mutable = CoreLink.single (.ofNat (ty.val / 256 % 2)) := by
    unfold global
    rcases Nat.mod_two_eq_zero_or_one (ty.val / 256) with h | h <;> rw [h] <;> rfl
  rw [← flag] at put
  straight [bind_ok]
  exact put

/-- The module's own type that a packed value refers to. -/
def refers (ty : Std.U32) : Option Nat :=
  match value ty with
  | .ref _ heap => if heap < 0 then none else some heap.toNat
  | _ => none

private theorem refers_eq (ty : Std.U32) (packed : Packed ty) : refers ty =
    if (ty.val % 256 = 99 ∨ ty.val % 256 = 100) ∧ 64 ≤ ty.val / 512 then some (ty.val / 512 - 64) else none := by
  unfold Packed at packed
  unfold refers value
  by_cases ref : ty.val % 256 = 99 ∨ ty.val % 256 = 100
  · have : (64 ≤ ty.val / 512) ↔ ¬heap ty < 0 := by unfold heap; omega
    have at_ : (heap ty).toNat = ty.val / 512 - 64 := by unfold heap; omega
    rcases ref with h | h <;> simp only [h] <;> by_cases neg : heap ty < 0 <;> simp [neg,this,at_]
  · rw [ite_eq_right (by tauto)]
    generalize ty.val % 256 = op at packed ref
    have : (105 ≤ op ∧ op ≤ 116) ∨ (123 ≤ op ∧ op ≤ 127) := by omega
    rcases this with h | h <;> obtain ⟨lo,hi⟩ := h <;> interval_cases op <;> rfl

theorem concrete_refers (ty : Std.U32) (packed : Packed ty) :
    ∃ o, concrete ty = ok o ∧ o.map (·.val) = refers ty := by
  rw [refers_eq ty packed]
  straight [concrete]
  by_cases ref : ty.val % 256 = 99 ∨ ty.val % 256 = 100
  · by_cases own : 64 ≤ ty.val / 512
    · obtain ⟨z,run,wrap,sum⟩ := Straight.minus32 ⟨ty.bv >>> 9⟩ 64#u32 (by rw [nine]; exact own)
      refine ⟨some z,(Straight.pass (is_ref ty) _).trans ?_,?_⟩
      · rw [decide_eq_true ref]
        refine (Straight.pass (ite_eq_left rfl) _).trans ?_
        have : (⟨ty.bv >>> 9⟩ : Std.U32) ≥ 64#u32 := by change 64 ≤ (⟨ty.bv >>> 9⟩ : Std.U32).val; rw [nine]; exact own
        change core.bool.Bool.then _ (decide ((⟨ty.bv >>> 9⟩ : Std.U32) ≥ 64#u32)) ty = _
        rw [decide_eq_true this]
        have call : concrete.closure.Insts.CoreOpsFunctionFnOnceTupleU32.call_once ty () = ok z := by
          straight [concrete.closure.Insts.CoreOpsFunctionFnOnceTupleU32.call_once]
          first | exact run | exact congrArg ok wrap
        exact Straight.pass call _
      · rw [ite_eq_left ⟨ref,own⟩,Option.map_some,sum,nine]; rfl
    · refine ⟨none,(Straight.pass (is_ref ty) _).trans ?_,(ite_eq_right (by tauto)).symm⟩
      rw [decide_eq_true ref]
      refine (Straight.pass (ite_eq_left rfl) _).trans ?_
      have : ¬(⟨ty.bv >>> 9⟩ : Std.U32) ≥ 64#u32 := by change ¬64 ≤ (⟨ty.bv >>> 9⟩ : Std.U32).val; rw [nine]; exact own
      change core.bool.Bool.then _ (decide ((⟨ty.bv >>> 9⟩ : Std.U32) ≥ 64#u32)) ty = _
      rw [decide_eq_false this]
      rfl
  · refine ⟨none,(Straight.pass (is_ref ty) _).trans ?_,(ite_eq_right (by tauto)).symm⟩
    rw [decide_eq_false ref]
    exact Straight.pass rfl _

/-- The map as the reference passes it. -/
def places (map : Slice Std.U32) : Array Nat := (map.val.map (·.val)).toArray

/-- Renumbering keeps the mutability and otherwise does what the reference
does. It fails for a type that has no new index below a million. -/
theorem remap_value_renames (ty : Std.U32) (map : Slice Std.U32) (packed : Packed ty) :
    ∃ r, remap_value ty map = ok r ∧ match r with
      | .Ok new => Packed new ∧ (global new).mutable = (global ty).mutable ∧
          WasmLink.Tables.renameValue (places map) (value ty) = .ok (value new)
      | .Err _ => ∃ i, refers ty = some i ∧ ∀ m, (places map)[i]? = some m → 1000000 ≤ m := by
  obtain ⟨o,run,own⟩ := concrete_refers ty packed
  unfold remap_value
  cases o with
  | none =>
    refine ⟨.Ok ty,Straight.pass run _,packed,rfl,?_⟩
    unfold refers at own
    split at own
    · next n h e =>
      rw [e]
      have : h < 0 := by by_contra k; rw [ite_eq_right k] at own; cases own
      simp only [WasmLink.Tables.renameValue,ite_eq_left this]
    · next k =>
      cases e : value ty with
      | ref n h => exact absurd e (k n h)
      | _ => rfl
  | some index =>
    have own : refers ty = some index.val := own.symm
    have was := own
    rw [refers_eq ty packed] at was
    split at was <;> [skip; cases was]
    next h =>
    obtain ⟨ref,big⟩ := h
    have was : ty.val / 512 - 64 = index.val := Option.some.inj was
    have here : (places map)[index.val]? = (map.val[index.val]?).map (·.val) := by simp [places]
    have at_ : (UScalar.cast .Usize index).val = index.val := by
      rw [UScalar.cast_val_eq]
      have : index.val < 2 ^ 32 := by scalar_tac
      have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by scalar_tac
      exact Nat.mod_eq_of_lt (by omega)
    have found : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32) map
        (UScalar.cast .Usize index) = ok map.val[index.val]? := by rw [← at_]; rfl
    have limit : MAX_TYPES.val = 1000000 := by unfold MAX_TYPES; rfl
    cases got : map.val[index.val]? with
    | none =>
      rw [got] at found here
      refine ⟨.Err (),by simp [run,lift,found,core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame],_,own,fun m h => ?_⟩
      rw [here] at h
      cases h
    | some m =>
      rw [got] at found here
      by_cases few : m.val < 1000000
      · have small : ty.val < 2 ^ 32 := by scalar_tac
        obtain ⟨sum,add,wrap,plus⟩ := Straight.plus32 m 64#u32 (by change _ + 64 ≤ _; scalar_tac)
        have plus : sum.val = m.val + 64 := plus
        let new : Std.U32 := (ty &&& 511#u32) ||| ⟨sum.bv <<< 9⟩
        have made : new.val = ty.val % 512 + (m.val + 64) * 512 := by
          have high : (⟨sum.bv <<< 9⟩ : Std.U32).val = (m.val + 64) <<< 9 := by
            change (sum.bv <<< 9).toNat = _
            rw [BitVec.toNat_shiftLeft,← plus,Nat.mod_eq_of_lt]
            · rfl
            · rw [Nat.shiftLeft_eq]
              change sum.val * 2 ^ 9 < 2 ^ 32
              omega
          have keep : (ty &&& 511#u32).val = ty.val % 512 := by
            rw [UScalar.val_and]
            exact Nat.and_two_pow_sub_one_eq_mod ty.val 9
          change ((ty &&& 511#u32) ||| (⟨sum.bv <<< 9⟩ : Std.U32)).val = _
          rw [UScalar.val_or,high,keep,Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt (by omega),Nat.shiftLeft_eq]
          omega
        refine ⟨.Ok new,?_,?_,?_,?_⟩
        · have : m < MAX_TYPES := by change m.val < MAX_TYPES.val; omega
          simp only [run,lift,bind_ok,found,core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,
            anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not,decide_eq_true this,Bool.not_true]
          simp only [add,wrap]
          straight [bind_ok]
        · unfold Packed heap at packed ⊢
          omega
        · unfold global
          simp only [made]
          congr 1
          simp only [eq_iff_iff]
          omega
        · have op : new.val % 256 = ty.val % 256 := by omega
          have up : heap new = m.val := by unfold heap; omega
          have was_ : heap ty = index.val := by unfold heap; omega
          unfold value
          rw [op,up,was_]
          rcases ref with h | h <;> simp [h,WasmLink.Tables.renameValue,here]
      · refine ⟨.Err (),?_,_,own,fun n h => ?_⟩
        · have : ¬m < MAX_TYPES := by change ¬m.val < MAX_TYPES.val; omega
          simp [run,lift,found,core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,this,
            anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not,core.fmt.Arguments.from_str,anyhow.__private.format_err]
          exact (ite_eq_left (by omega)).trans (Straight.pass rfl _)
        · rw [here] at h
          cases h
          exact Nat.le_of_not_lt few

#print axioms write_value_put
#print axioms write_global_put
#print axioms concrete_refers
#print axioms remap_value_renames

end WasmValues
