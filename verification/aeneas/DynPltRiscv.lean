import DynPltBits
import DynPltArchRust
import RiscvEncoding
import IteratorIndex

/-! The high field includes the carry for a sign-extended low immediate.
Both load opcodes use the same low patcher. -/
open Aeneas Aeneas.Std Result bald_riscv_encoding
namespace Relr.Dynamic.PltArch.Extracted
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem high (v : Std.I64) (fit : v.val + 2048 < 2^63) :
    ∃ h, patch_hi20 0xe17#u32 v = ok h ∧
      (h.val : Int) = 0xe17 + ((v.val + 2048) / 4096 % 1048576) * 4096 := by
  obtain ⟨x,add,hx⟩ := Relr.Dynamic.Extracted.returned
    (I64.add_spec (x := v) (y := 2048#i64) (by scalar_tac) (by scalar_tac))
  let y : Std.I64 := ⟨x.bv.sshiftRight 12⟩
  have shift : x >>> 12#i32 = ok y := rfl
  have hy : y.val = x.val / 4096 := by
    change (x.bv.sshiftRight 12).toInt = _
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    rfl
  let a := IScalar.hcast .U32 y &&& 1048575#u32
  let b : Std.U32 := ⟨a.bv <<< 12⟩
  have ha : a.val = (y.val % 1048576).toNat := signedLow y 20 (by decide)
  have hb : b.val = a.val * 2^12 := left a 12 (by omega)
  have shl : a <<< 12#i32 = ok b := rfl
  refine ⟨0xe17#u32 ||| b,?_,?_⟩
  · simp only [patch_hi20,add,shift,lift,bind_ok]
    change (do let t ← a <<< 12#i32; ok (0xe17#u32 ||| t)) = _
    simp only [shl,bind_tc_ok]
  · change ((3607 ||| b.val : Nat) : Int) = _
    rw [hb,insert 12 20 _ _ (by decide) (by omega)]
    change x.val = v.val + 2048 at hx
    omega

def loadOp (narrow : Bool) : Std.U32 := if narrow then 0xe2e03#u32 else 0xe3e03#u32

theorem low (narrow : Bool) (v : Std.I64) :
    ∃ l, patch_lo12_i (loadOp narrow) v = ok l ∧
      (l.val : Int) = (if narrow then 0xe2e03 else 0xe3e03) + v.val % 4096 * 1048576 := by
  let a := IScalar.hcast .U32 v &&& 4095#u32
  let b : Std.U32 := ⟨a.bv <<< 20⟩
  have ha : a.val = (v.val % 4096).toNat := signedLow v 12 (by decide)
  have hb : b.val = a.val * 2^20 := left a 20 (by omega)
  have hc : (loadOp narrow &&& 1048575#u32) = loadOp narrow := by cases narrow <;> rfl
  have shl : a <<< 20#i32 = ok b := rfl
  refine ⟨loadOp narrow ||| b,?_,?_⟩
  · simp only [patch_lo12_i,lift,bind_ok,hc]
    change (do let t ← a <<< 20#i32; ok (loadOp narrow ||| t)) = _
    simp only [shl,bind_tc_ok]
  · change (((loadOp narrow).val ||| b.val : Nat) : Int) = _
    rw [hb,insert 20 12 _ _ (by cases narrow <;> decide) (by omega)]
    cases narrow <;> simp [loadOp] <;> omega

theorem riscv (narrow : Bool) (pc slot : Int) (v : Std.I64)
    (delta : v.val = slot - pc) (fit : slot - pc + 2048 < 2^63) :
    (do let h ← patch_hi20 0xe17#u32 v
        let l ← patch_lo12_i (loadOp narrow) v
        ok [(h.val : Int),l.val,0xe0367,0x13]) = ok (Rust.rv narrow pc slot) := by
  obtain ⟨h,hh,he⟩ := high v (by omega)
  obtain ⟨l,hl,le⟩ := low narrow v
  simp [hh,hl,he,le,delta,Rust.rv]

#print axioms high
#print axioms low
#print axioms riscv
end Relr.Dynamic.PltArch.Extracted
