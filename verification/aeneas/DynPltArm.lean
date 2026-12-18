import DynPltBits
import DynPltArchRust
import PltInsn
import IteratorIndex

/-! Instructions from the actual ARM writer closures. The AArch64 page
difference uses a checked signed subtraction after casting both addresses. -/
open Aeneas Aeneas.Std Result bald_output_plt Relr.Dynamic.Extracted
namespace Relr.Dynamic.PltArch.Extracted
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem patchAdr (v : Std.I64) :
    ∃ w, bald_aarch64_encoding.patch_adr 0x90000010#u32 v = ok w ∧
      (w.val : Int) = 0x90000010 + v.val % 4 * 536870912 + v.val / 4 % 524288 * 32 := by
  let u := IScalar.hcast .U32 v
  let l := u &&& 3#u32
  let a : Std.U32 := ⟨l.bv <<< 29⟩
  let q : Std.U32 := ⟨u.bv >>> 2⟩
  let h := q &&& 524287#u32
  let b : Std.U32 := ⟨h.bv <<< 5⟩
  have hu : u.val = (v.val % 2^32).toNat := IScalar.hcast_val_eq _ _
  have hl : l.val = (v.val % 4).toNat := signedLow v 2 (by decide)
  have ha : a.val = l.val * 2^29 := left l 29 (by omega)
  have hq : q.val = u.val / 4 := by
    change (u.bv >>> 2).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have hh : h.val = q.val % 524288 := Nat.and_two_pow_sub_one_eq_mod _ 19
  have hb : b.val = h.val * 2^5 := left h 5 (by omega)
  have low : l <<< 29#i32 = ok a := rfl
  have shr : u >>> 2#i32 = ok q := rfl
  have high : h <<< 5#i32 = ok b := rfl
  refine ⟨(0x90000010#u32 ||| a) ||| b,?_,?_⟩
  · unfold l u at low
    unfold u at shr
    unfold h at high
    simp only [bald_aarch64_encoding.patch_adr,lift,low,shr,high,bind_ok]
    rfl
  · change (((2415919120 ||| a.val ||| b.val) : Nat) : Int) = _
    rw [ha,hb,insert 29 2 _ _ (by decide) (by omega),insert 5 19 _ _ (by omega) (by omega)]
    omega

private def pageI (v : Std.U64) := UScalar.hcast .I64 v &&& (~~~ 4095#i64)

private theorem pageI_val (v : Std.U64) (bound : v.val < 2^63) :
    (pageI v).val = (v.val : Int) / 4096 * 4096 := by
  have bits : (pageI v).bv.toNat = v.val &&& (2^64 - 4096) := by
    unfold pageI
    rw [IScalar.bv_and, BitVec.toNat_and]
    rfl
  change (pageI v).bv.toInt = _
  rw [BitVec.toInt_eq_toNat_cond,bits,clearBottom _ _ 12 52 (by decide) (by decide)]
  change (if 2 * _ < 2^64 then _ else _) = _
  split <;> omega

variable {T : Type} (inst : core.ops.function.Fn T (bald_input_types.GlobalId × Std.U64) Bool)

theorem adrp (pc slot : Std.U64) (hp : pc.val < 2^63) (hs : slot.val < 2^63) :
    ∃ w, write_plt_aarch64.closure.Insts.CoreOpsFunctionFnTupleU32U64U64U32.call
        inst () (16#u32,pc,slot) = ok w ∧
      let v := (slot.val : Int) / 4096 - (pc.val : Int) / 4096
      (w.val : Int) = 0x90000010 + v % 4 * 536870912 + v / 4 % 524288 * 32 := by
  have p := pageI_val pc hp
  have s := pageI_val slot hs
  obtain ⟨d,sub,hd⟩ := returned (I64.sub_spec (x := pageI slot) (y := pageI pc)
    (by scalar_tac) (by scalar_tac))
  let q : Std.I64 := ⟨d.bv.sshiftRight 12⟩
  have shift : d >>> 12#i32 = ok q := rfl
  have hq : q.val = d.val / 4096 := by
    change (d.bv.sshiftRight 12).toInt = _
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    rfl
  obtain ⟨w,run,hw⟩ := patchAdr q
  refine ⟨w,?_,?_⟩
  · simp only [write_plt_aarch64.closure.Insts.CoreOpsFunctionFnTupleU32U64U64U32.call,
      uncurry_apply_pair,lift,bind_ok]
    change (do let diff ← pageI slot - pageI pc
               let v ← diff >>> 12#i32
               bald_aarch64_encoding.patch_adr 0x90000010#u32 v) = _
    simp only [sub,shift,bind_tc_ok]
    exact run
  · have delta : q.val = (slot.val : Int)/4096 - (pc.val : Int)/4096 := by omega
    rw [delta] at hw
    exact hw

theorem armAdd (slot : Std.U64) :
    ∃ w, write_plt_aarch64.closure_2.Insts.CoreOpsFunctionFnTupleU32U32U64U32.call
        inst () (16#u32,16#u32,slot) = ok w ∧
      (w.val : Int) = 0x91000000 + 16 + 16*32 + slot.val % (4096 : Int) * 1024 := by
  let a := UScalar.cast .U32 (slot &&& 4095#u64)
  let b : Std.U32 := ⟨a.bv <<< 10⟩
  have ha : a.val = slot.val % 4096 := by
    unfold a
    rw [UScalar.cast_val_eq]
    change (slot.val &&& (2^12-1)) % 2^32 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hb : b.val = a.val * 2^10 := left a 10 (by omega)
  have shl : a <<< 10#i32 = ok b := rfl
  refine ⟨0x91000210#u32 ||| b,?_,?_⟩
  · have reg : 16#u32 <<< 5#i32 = ok 512#u32 := rfl
    simp only [write_plt_aarch64.closure_2.Insts.CoreOpsFunctionFnTupleU32U32U64U32.call,
      uncurry_apply_pair,lift,bind_ok,reg]
    change (do let t ← a <<< 10#i32; ok (0x91000210#u32 ||| t)) = _
    simp only [shl,bind_tc_ok]
  · change ((2432696848 ||| b.val : Nat) : Int) = _
    rw [hb,insert 10 12 _ _ (by decide) (by omega)]
    omega

theorem armLdr (slot : Std.U64) :
    ∃ w, write_plt_aarch64.closure_1.Insts.CoreOpsFunctionFnTupleU32U32U64U32.call
        inst () (17#u32,16#u32,slot) = ok w ∧
      (w.val : Int) = 0xf9400000 + 17 + 16*32 + slot.val % (4096 : Int) / 8 * 1024 := by
  let x := slot &&& 4095#u64
  let q : Std.U64 := ⟨x.bv >>> 3⟩
  let a := UScalar.cast .U32 q
  let b : Std.U32 := ⟨a.bv <<< 10⟩
  have hx : x.val = slot.val % 4096 := Nat.and_two_pow_sub_one_eq_mod _ 12
  have hq : q.val = x.val / 8 := right x 3
  have ha : a.val = q.val % 2^32 := UScalar.cast_val_eq _ _
  have hb : b.val = a.val * 2^10 := left a 10 (by omega)
  have shift : x >>> 3#i32 = ok q := rfl
  have shl : a <<< 10#i32 = ok b := rfl
  refine ⟨0xf9400211#u32 ||| b,?_,?_⟩
  · unfold a at shl
    have reg : 16#u32 <<< 5#i32 = ok 512#u32 := rfl
    simp only [write_plt_aarch64.closure_1.Insts.CoreOpsFunctionFnTupleU32U32U64U32.call,
      uncurry_apply_pair,lift,bind_ok,reg]
    change (do let y ← x >>> 3#i32
               let t ← UScalar.cast .U32 y <<< 10#i32
               ok (0xf9400211#u32 ||| t)) = _
    simp only [shift,shl,bind_tc_ok]
  · change ((4181721617 ||| b.val : Nat) : Int) = _
    rw [hb,insert 10 12 _ _ (by decide) (by omega)]
    omega

theorem aarch64 (pc slot : Std.U64) (hp : pc.val < 2^63) (hs : slot.val < 2^63) :
    (do let a ← write_plt_aarch64.closure.Insts.CoreOpsFunctionFnTupleU32U64U64U32.call
          inst () (16#u32,pc,slot)
        let l ← write_plt_aarch64.closure_1.Insts.CoreOpsFunctionFnTupleU32U32U64U32.call
          inst () (17#u32,16#u32,slot)
        let b ← write_plt_aarch64.closure_2.Insts.CoreOpsFunctionFnTupleU32U32U64U32.call
          inst () (16#u32,16#u32,slot)
        ok [(a.val : Int),l.val,b.val,0xd61f0220]) = ok (Rust.a64 pc.val slot.val) := by
  obtain ⟨a,ea,ha⟩ := adrp inst pc slot hp hs
  obtain ⟨l,el,hl⟩ := armLdr inst slot
  obtain ⟨b,eb,hb⟩ := armAdd inst slot
  simp [ea,ha,el,hl,eb,hb,Rust.a64]

theorem armImmediate (value shift : Std.U32) (range : shift.val ≤ 24)
    (byte : value.val / 2^shift.val < 256) :
    ∃ w, arm_plt_split.closure.Insts.CoreOpsFunctionFnPairU32U32PairU32U32.call
        () (value,shift) = ok (w,value) ∧
      w.val = (32 - shift.val) / 2 % 16 * 256 + value.val / 2^shift.val := by
  obtain ⟨u,sub,hu,_⟩ := returned (U32.sub_spec (x := 32#u32) (y := shift) (by scalar_tac))
  obtain ⟨v,div,hv⟩ := returned (U32.div_spec u (y := 2#u32) (by decide))
  obtain ⟨r,rem,hr⟩ := returned (U32.rem_spec v (y := 16#u32) (by decide))
  obtain ⟨x,shr,hx,_⟩ := returned (U32.ShiftRight_spec value shift (by omega))
  change u.val = 32 - shift.val at hu
  change v.val = u.val / 2 at hv
  change r.val = v.val % 16 at hr
  rw [Nat.shiftRight_eq_div_pow] at hx
  let a : Std.U32 := ⟨r.bv <<< 8⟩
  have ha : a.val = r.val * 2^8 := left r 8 (by omega)
  have shl : r <<< 8#i32 = ok a := rfl
  refine ⟨a ||| x,?_,?_⟩
  · simp only [arm_plt_split.closure.Insts.CoreOpsFunctionFnPairU32U32PairU32U32.call,
      uncurry_apply_pair,lift,bind_ok]
    change (do let i ← 32#u32 - shift
               let j ← i / 2#u32
               let k ← j % 16#u32
               let b ← k <<< 8#i32
               let t ← value >>> shift
               ok (b ||| t,value)) = _
    simp only [sub,div,rem,shr,shl,bind_tc_ok]
  · change a.val ||| x.val = _
    rw [insertLow 8 _ _ (by omega) (by omega)]
    omega

private def armOpcode (first plus : Bool) : Std.U32 :=
  if first then (if plus then 0xe28fc000#u32 else 0xe24fc000#u32)
  else (if plus then 0xe28cc000#u32 else 0xe24cc000#u32)

theorem splitField (first plus : Bool) (value shift : Std.U32) (k : Nat)
    (range : k ≤ 12) (rotation : shift.val = 2*k)
    (byte : value.val / 2^shift.val < 256) :
    (do let enc ← arm_plt_split.closure.Insts.CoreOpsFunctionFnPairU32U32PairU32U32.call
          () (value,shift)
        ok ((armOpcode first plus ||| enc.1).val : Int)) =
      ok (Rust.armOp first plus (value.val / 2^shift.val : Nat) k) := by
  obtain ⟨w,run,hw⟩ := armImmediate value shift (by omega) byte
  simp only [run,bind_ok]
  change ok (((armOpcode first plus).val ||| w.val : Nat) : Int) = _
  rw [insertLow 12 _ _ (by cases first <;> cases plus <;> decide) (by omega)]
  generalize value.val / 2^shift.val = n at *
  cases first <;> cases plus <;> simp [armOpcode,Rust.armOp] <;> omega

#print axioms splitField
#print axioms armImmediate
#print axioms patchAdr
#print axioms adrp
#print axioms armAdd
#print axioms armLdr
#print axioms aarch64
end Relr.Dynamic.PltArch.Extracted
