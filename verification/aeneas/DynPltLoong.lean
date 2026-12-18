import DynPltBits
import DynPltArchRust
import ElfLoongarch

/-! All four words, including the signed carry into the next page and
the LA32/LA64 load choice. Addresses may wrap at the top of u64. -/
open Aeneas Aeneas.Std Result bald_elf_loongarch
namespace Relr.Dynamic.PltArch.Extracted
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def pageBase (v : Std.U64) := v &&& (~~~ 4095#u64)

theorem pageBase_val (v : Std.U64) : (pageBase v).val = v.val / 4096 * 4096 := by
  change v.val &&& (2^64 - 4096) = _
  rw [clearBottom _ _ 12 52 (by decide) (by decide)]
  have : v.val < 2^64 := v.bv.isLt
  omega

theorem hiPage (v pc : Std.U64) :
    ∃ i, hi20 v pc = ok i ∧ (i.val : Int) =
      (((v.val : Int) + 2048) / 4096 - pc.val / (4096 : Int)) % 1048576 := by
  let u := core.num.U64.wrapping_add v 2048#u64
  let b := core.num.U64.wrapping_sub (pageBase u) (pageBase pc)
  let q : Std.U64 := ⟨b.bv >>> 12⟩
  have shift : b >>> 12#i32 = ok q := rfl
  have hq : q.val = b.val / 4096 := right b 12
  have hu : u.val = (v.val + 2048) % 2^64 := by
    simp [u,core.num.U64.wrapping_add_val_eq,Std.U64.size,Std.U64.numBits]
  have hb : b.val = ((pageBase u).val + (2^64 - (pageBase pc).val)) % 2^64 := by
    simp [b,core.num.U64.wrapping_sub_val_eq,Std.U64.size,Std.U64.numBits]
  rw [pageBase_val,pageBase_val] at hb
  have hpc : pc.val < 2^64 := pc.bv.isLt
  refine ⟨UScalar.cast .U32 (q &&& 1048575#u64),?_,?_⟩
  · simp only [hi20,lift,page,bind_ok]
    unfold b u pageBase at shift
    simp only [shift,bind_ok]
  · rw [UScalar.cast_val_eq]
    change (((q.val &&& (2^20-1)) % 2^32 : Nat) : Int) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega

theorem loongJump (v : Std.U64) :
    ∃ i, j20 0x1a00000f#u32 v = ok i ∧ i.val = 0x1a00000f + v.val % 1048576 * 32 := by
  let a := UScalar.cast .U32 (v &&& 1048575#u64)
  let b : Std.U32 := ⟨a.bv <<< 5⟩
  have ha : a.val = v.val % 1048576 := by
    unfold a
    rw [UScalar.cast_val_eq]
    change (v.val &&& (2^20-1)) % 2^32 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hb : b.val = a.val * 2^5 := left a 5 (by omega)
  have shl : a <<< 5#i32 = ok b := rfl
  refine ⟨0x1a00000f#u32 ||| b,?_,?_⟩
  · simp only [j20,lift,bind_ok]
    unfold a at shl
    simp only [shl,bind_ok]
    rfl
  · change 436207631 ||| b.val = _
    rw [hb,insert 5 20 _ _ (by decide) (by omega),ha]
    rfl

private def ldWord (n : Bool) := if n then 0x288001ef#u32 else 0x28c001ef#u32

theorem loongLoad (n : Bool) (v : Std.U64) :
    ∃ i, k12 (ldWord n) v = ok i ∧ i.val = (ldWord n).val + v.val % 4096 * 1024 := by
  let a := UScalar.cast .U32 (v &&& 4095#u64)
  let b : Std.U32 := ⟨a.bv <<< 10⟩
  have ha : a.val = v.val % 4096 := by
    unfold a
    rw [UScalar.cast_val_eq]
    change (v.val &&& (2^12-1)) % 2^32 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hb : b.val = a.val * 2^10 := left a 10 (by omega)
  have shl : a <<< 10#i32 = ok b := rfl
  refine ⟨ldWord n ||| b,?_,?_⟩
  · simp only [k12,lift,bind_ok]
    unfold a at shl
    simp only [shl,bind_ok]
    cases n <;> rfl
  · change (ldWord n).val ||| b.val = _
    rw [hb,insert 10 12 _ _ (by cases n <;> decide) (by omega),ha]
    rfl

theorem loong (n : Bool) (pc slot : Std.U64) :
    (do let a ← plt_entry slot pc n
        ok (a.val.map fun i => (i.val : Int))) = ok (Rust.la n pc.val slot.val) := by
  obtain ⟨h,hh,he⟩ := hiPage slot pc
  obtain ⟨j,hj,je⟩ := loongJump (UScalar.cast .U64 h)
  obtain ⟨k,hk,ke⟩ := loongLoad n slot
  have widen : (UScalar.cast .U64 h).val = h.val := by
    rw [UScalar.cast_val_eq]
    have : h.val < 2^32 := h.bv.isLt
    exact Nat.mod_eq_of_lt (show h.val < 2^64 by omega)
  rw [widen] at je
  have ld : (if n then ok PLT_ENTRY_LD_W else Array.index_usize PLT_ENTRY 1#usize) =
      ok (ldWord n) := by cases n <;> unfold PLT_ENTRY_LD_W PLT_ENTRY <;> rfl
  have head : Array.index_usize PLT_ENTRY 0#usize = ok 0x1a00000f#u32 := by
    unfold PLT_ENTRY
    rfl
  have end1 : Array.index_usize PLT_ENTRY 2#usize = ok 0x4c0001ed#u32 := by
    unfold PLT_ENTRY
    rfl
  have end2 : Array.index_usize PLT_ENTRY 3#usize = ok 0x2a0000#u32 := by
    unfold PLT_ENTRY BREAK
    rfl
  simp only [plt_entry, ld, head, hh, hj, hk, lift, bind_ok, end1, end2]
  change ok [(j.val : Int), k.val, 0x4c0001ed, 0x2a0000] = _
  simp only [Rust.la,ok.injEq,List.cons.injEq,and_true]
  constructor
  · omega
  · cases n <;> simp [ldWord] at ke ⊢ <;> omega

#print axioms hiPage
#print axioms loongJump
#print axioms loongLoad
#print axioms loong
end Relr.Dynamic.PltArch.Extracted
