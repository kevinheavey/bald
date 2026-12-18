import DynPltArchRust
import PltInsn

/-! The signed LARL displacement uses halfwords, including for targets
below the instruction. Both the address difference and the encoded field wrap. -/
open Aeneas Aeneas.Std Result bald_output_plt
namespace Relr.Dynamic.PltArch.Extracted
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem s390 (pc slot : Std.U64) :
    (do let i ← write_plt_s390x.closure.Insts.CoreOpsFunctionFnPairU64U64U32.call
          () (pc, slot)
        ok [(0xc0 : Int),0x10,i.val]) = ok (Rust.s390 pc.val slot.val) := by
  let d := core.num.U64.wrapping_sub slot pc
  let s := UScalar.hcast .I64 d
  let q : Std.I64 := ⟨s.bv.sshiftRight 1⟩
  have shift : s >>> 1#i32 = ok q := rfl
  have hp : pc.val < 2^64 := pc.bv.isLt
  have hd : d.val = (slot.val + (2^64 - pc.val)) % 2^64 := by
    simp [d,core.num.U64.wrapping_sub_val_eq,Std.U64.size,Std.U64.numBits]
  have hs : s.val = if 2 * d.val < 2^64 then (d.val : Int) else (d.val : Int) - 2^64 := by
    change s.bv.toInt = _
    rw [BitVec.toInt_eq_toNat_cond]
    rfl
  have hq : q.val = s.val / 2 := by
    change (s.bv.sshiftRight 1).toInt = _
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    rfl
  unfold s d at shift
  simp only [write_plt_s390x.closure.Insts.CoreOpsFunctionFnPairU64U64U32.call,
    uncurry_apply_pair,lift,bind_ok,shift,IScalar.hcast_val_eq,
    Rust.s390,ok.injEq,List.cons.injEq,true_and,and_true]
  change ((q.val % 2^32).toNat : Int) = _
  split at hs <;> omega

#print axioms s390
end Relr.Dynamic.PltArch.Extracted
