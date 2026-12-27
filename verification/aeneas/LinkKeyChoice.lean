import LinkKeyRebase

/-! Archive key selection for a physical occurrence. A retained row
packs two flags below a one-based key. The table probe is lazy, and a
valid but unpartitioned key must fall back to ordinary name interning. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Keys
open KeyNumbers
set_option maxHeartbeats 2000000

def saved (bits : Std.Usize) : Std.Usize := ⟨bits.bv.ushiftRight 2⟩

theorem saved_value (bits : Std.Usize) : (saved bits).val = bits.val / 4 := by
  change bits.val >>> 2 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem decode (bits : Std.Usize) : bits >>> 2#i32 = ok (saved bits) := by
  change UScalar.shiftRight bits 2 = _
  have small : 2 < UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  rw [UScalar.shiftRight,ite_eq_left small]
  rfl

private theorem decodeBoth (bits : Std.Usize) :
    bits >>> 2#i32 = ok (saved bits) ∧
    Std.Usize.wrapping_shr bits (IScalar.hcast .U32 2#i32) = saved bits := by
  refine ⟨decode bits,(UScalar.eq_equiv_bv_eq _ _).mpr ?_⟩
  change bits.bv.ushiftRight (2 % UScalarTy.Usize.numBits) = bits.bv.ushiftRight 2
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

abbrev Retained := Option (Slice Std.Usize)
abbrev Probe := Unit → Result Std.Usize

def candidate (ks : Retained) (row : Std.Usize) (probe : Probe) : Result Std.Usize :=
  match ks with
  | none => probe ()
  | some packed =>
    match packed.val[row.val]? with
    | none => fail .arrayOutOfBounds
    | some bits => if bits.val / 4 = 0 then probe () else ok (saved bits)

variable {T : Type}

def accept (seen : Slice T) (k : Std.Usize) : Result (Option (T × Std.U32)) :=
  if k.val < 2^31 then
    ok (if k.val = 0 then none else seen.val[k.val-1]?.map fun cell => (cell,UScalar.cast .U32 k))
  else fail .assertionFailure

private theorem wrapped (seen : Slice T) (k : Std.Usize) :
    seen.val[(core.num.Usize.wrapping_sub k 1#usize).val]? =
      if k.val = 0 then none else seen.val[k.val-1]? := by
  have max : UScalar.size .Usize = Std.Usize.max + 1 := by
    simp only [UScalar.size,UScalarTy.Usize_numBits_eq,Usize.max,Usize.numBits]
    have : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
    omega
  have bound : k.val ≤ Std.Usize.max := by scalar_tac
  rw [core.num.Usize.wrapping_sub_val_eq,max]
  simp only [UScalar.ofNatCore_val_eq,Nat.add_sub_cancel]
  split
  · rename_i zero
    rw [zero,Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
    exact List.getElem?_eq_none (Slice.length_ineq seen)
  · rw [show k.val + Std.Usize.max = (k.val-1) + (Std.Usize.max + 1) by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

private def finish (seen : Slice T) (k : Std.Usize) : Result (Option (T × Std.U32)) := do
  let tag ← bald_resolve_occ.KEYED
  massert (k < UScalar.cast .Usize tag)
  let idx := core.num.Usize.wrapping_sub k 1#usize
  let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) seen idx
  let cf ← core.option.Try.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue cell => ok (some (cell,UScalar.cast .U32 k))
  | core.ops.control_flow.ControlFlow.Break residual => core.option.FromResidual.from_residual (T × Std.U32) residual

private theorem finished (seen : Slice T) (k : Std.Usize) : finish seen k = accept seen k := by
  have tag : (UScalar.cast .Usize 0x80000000#u32).val = 2^31 := by scalar_tac
  have lt : k < UScalar.cast .Usize 0x80000000#u32 ↔ k.val < 2^31 := by
    change k.val < (UScalar.cast .Usize 0x80000000#u32).val ↔ _
    rw [tag]
  simp only [finish,mark,bind_ok,massert,lt,accept]
  split
  · have get (i : Std.Usize) :
        core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice _) seen i = ok seen.val[i.val]? := by
      simp [core.slice.Slice.get]
    rw [bind_ok,get,wrapped,bind_ok]
    split
    · simp [core.option.Try.branch,core.option.FromResidual.from_residual]
    · cases seen.val[k.val-1]? <;>
        simp [core.option.Try.branch,core.option.FromResidual.from_residual]
  · simp

def choose (ks : Retained) (row len : Std.Usize) (seen : Slice T) (probe : Probe) :
    Result (Option (T × Std.U32)) :=
  if len.val = 0 ∨ seen.val.length = 0 then ok none
  else do
    let k ← candidate ks row probe
    accept seen k

private theorem zero (x : Std.Usize) : x = 0#usize ↔ x.val = 0 :=
  ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩

theorem choice (ks : Retained) (row len : Std.Usize) (seen : Slice T) (probe : Probe) :
    occurrence_key (BuiltinFnOnce ..) ks row len seen probe = choose ks row len seen probe := by
  by_cases empty : len.val = 0
  · simp [occurrence_key,choose,(zero len).mpr empty]
  by_cases out : seen.val.length = 0
  · simp [occurrence_key,choose,zero,empty,out]
  simp only [occurrence_key,choose,zero,empty,out,or_self,ite_false,core.slice.Slice.is_empty,
    Slice.length,bind_ok,decide_eq_true_eq,lift,BuiltinFnOnce,← finished]
  cases ks with
  | none => simp [candidate,finish]; rfl
  | some xs =>
    cases read : xs.val[row.val]? with
    | none => simp [Slice.index_usize,read,candidate]
    | some bits =>
      simp only [Slice.index_usize,Slice.getElem?_Usize_eq,read,bind_ok,decodeBoth,saved_value,candidate]
      split <;> simp [finish] <;> rfl

end LinkReference.Keys
