import ElfHash
import DynHash
import DynHashLoops
import LoopRounds

/-! `elf_hash` and `elf_hash_cstr` compute the SysV hash of ELF. The second reads until the first zero. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_hash
open Relr.Dynamic (HashIndex.sysvHash)
open Relr.Dynamic.Index.Extracted (nextItem exhausted)
namespace SysvHash
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false

/-- One byte more. -/
def one (h c : Nat) : Nat := let v := (16*h+c) % 2^32; (v % 2^28) ^^^ (16*(v / 2^28))

theorem hash_eq (text : List Nat) : HashIndex.sysvHash text = text.foldl one 0 := rfl

private theorem nibble (m : Nat) (h : m < 256) : m &&& 240 = 16*(m/16) := by
  have : ∀ m : Fin 256, m.val &&& 240 = 16*(m.val/16) := by decide +kernel
  exact this ⟨m,h⟩

/-- What the loops do to the hash. -/
def turn (h : Std.U32) (b : Std.U8) : Std.U32 :=
  let v := core.num.U32.wrapping_add ⟨h.bv <<< 4⟩ (core.convert.num.FromU32U8.from b)
  (v &&& 268435455#u32) ^^^ (⟨v.bv >>> 24⟩ &&& 240#u32)

theorem turn_val (h : Std.U32) (b : Std.U8) : (turn h b).val = one h.val b.val := by
  have small : b.val < 2^8 := by simpa using b.hBounds
  have wide : h.val < 2^32 := by simpa using h.hBounds
  have byte : (core.convert.num.FromU32U8.from b).val = b.val := by
    change (BitVec.setWidth 32 b.bv).toNat = _
    rw [BitVec.toNat_setWidth_of_le (by decide)]; rfl
  unfold turn one
  extract_lets v n
  have v_ : v.val = n := by
    show (core.num.U32.wrapping_add ⟨h.bv <<< 4⟩ (core.convert.num.FromU32U8.from b)).val = _
    rw [core.num.U32.wrapping_add_val_eq,byte,UScalar.size_def]
    have : (⟨h.bv <<< 4⟩ : Std.U32).val = (h.val * 2^4) % 2^32 := by
      show (h.bv <<< 4).toNat = _
      rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]; rfl
    rw [this]
    show (_ + _) % 2^32 = (16*h.val + b.val) % 2^32
    omega
  have lt : n < 2^32 := Nat.mod_lt _ (by decide)
  have low : (v &&& 268435455#u32).val = n % 2^28 := by
    show (v.bv &&& 268435455#32).toNat = _
    rw [BitVec.toNat_and,← Nat.and_two_pow_sub_one_eq_mod]
    exact congrArg (· &&& _) v_
  have high : ((⟨v.bv >>> 24⟩ : Std.U32) &&& 240#u32).val = 16*(n / 2^28) := by
    show (v.bv >>> 24 &&& 240#32).toNat = _
    rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    show v.val / 2^24 &&& 240 = _
    rw [v_,nibble _ (by omega)]; omega
  show ((v &&& 268435455#u32).bv ^^^ ((⟨v.bv >>> 24⟩ : Std.U32) &&& 240#u32).bv).toNat = _
  rw [BitVec.toNat_xor]
  exact congrArg₂ (· ^^^ ·) low high

theorem cstr_loop (s : Slice Std.U8) : ∀ (xs : List Std.U8) (i : Nat) (h : Std.U32), s.val.drop i = xs →
    ∃ r, elf_hash_cstr_loop ⟨s,i⟩ h = ok r ∧ r.val = ((xs.takeWhile (· ≠ 0#u8)).map UScalar.val).foldl one h.val
  | [], i, h, eq => by
    unfold elf_hash_cstr_loop
    rw [loop.eq_1]
    simp [elf_hash_cstr_loop.body,exhausted s i eq]
  | x :: xs, i, h, eq => by
    have rest : s.val.drop (i+1) = xs := by rw [← List.drop_drop,eq]; rfl
    by_cases zero : x = 0#u8
    · unfold elf_hash_cstr_loop
      rw [loop.eq_1]
      simp [elf_hash_cstr_loop.body,nextItem s i x xs eq,zero]
    · obtain ⟨r,ran,is⟩ := cstr_loop s xs (i+1) (turn h x) rest
      refine ⟨r,(LoopRounds.more ?_).trans ran,by
        rw [is,turn_val,List.takeWhile_cons_of_pos (by simpa using zero)]; rfl⟩
      simp only [elf_hash_cstr_loop.body,nextItem s i x xs eq,uncurry,zero,ite_false,lift,bind_ok,bind_tc_ok,
        Straight.shl _ _ (show 0 ≤ (4#i32 : Std.I32).val ∧ (4#i32 : Std.I32).toNat < UScalarTy.U32.numBits by decide),
        Straight.shr _ _ (show 0 ≤ (24#i32 : Std.I32).val ∧ (24#i32 : Std.I32).toNat < UScalarTy.U32.numBits by decide),
        Straight.shlU32 _ _ (show 0 ≤ (4#i32 : Std.I32).val ∧ (4#i32 : Std.I32).toNat < 32 by decide),
        Straight.shrU32 _ _ (show 0 ≤ (24#i32 : Std.I32).val ∧ (24#i32 : Std.I32).toNat < 32 by decide)]
      rfl

theorem whole_loop (s : Slice Std.U8) : ∀ (xs : List Std.U8) (i : Nat) (h : Std.U32), s.val.drop i = xs →
    ∃ r, elf_hash_loop ⟨s,i⟩ h = ok r ∧ r.val = (xs.map UScalar.val).foldl one h.val
  | [], i, h, eq => by
    unfold elf_hash_loop
    rw [loop.eq_1]
    simp [elf_hash_loop.body,exhausted s i eq]
  | x :: xs, i, h, eq => by
    have rest : s.val.drop (i+1) = xs := by rw [← List.drop_drop,eq]; rfl
    obtain ⟨r,ran,is⟩ := whole_loop s xs (i+1) (turn h x) rest
    refine ⟨r,(LoopRounds.more ?_).trans ran,by rw [is,turn_val]; simp⟩
    simp only [elf_hash_loop.body,nextItem s i x xs eq,uncurry,lift,bind_ok,bind_tc_ok,
      Straight.shl _ _ (show 0 ≤ (4#i32 : Std.I32).val ∧ (4#i32 : Std.I32).toNat < UScalarTy.U32.numBits by decide),
      Straight.shr _ _ (show 0 ≤ (24#i32 : Std.I32).val ∧ (24#i32 : Std.I32).toNat < UScalarTy.U32.numBits by decide),
      Straight.shlU32 _ _ (show 0 ≤ (4#i32 : Std.I32).val ∧ (4#i32 : Std.I32).toNat < 32 by decide),
      Straight.shrU32 _ _ (show 0 ≤ (24#i32 : Std.I32).val ∧ (24#i32 : Std.I32).toNat < 32 by decide)]
    rfl

/-- The hash of a whole slice. -/
theorem whole (s : Slice Std.U8) : ∃ h, elf_hash s = ok h ∧ h.val = HashIndex.sysvHash (s.val.map UScalar.val) := by
  simp only [elf_hash,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,bind_tc_ok]
  exact whole_loop s s.val 0 0#u32 rfl

/-- The hash of the bytes before the first zero. -/
theorem cstr (s : Slice Std.U8) : ∃ h, elf_hash_cstr s = ok h ∧
    h.val = HashIndex.sysvHash ((s.val.takeWhile (· ≠ 0#u8)).map UScalar.val) := by
  simp only [elf_hash_cstr,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,bind_tc_ok]
  exact cstr_loop s s.val 0 0#u32 rfl

#print axioms whole
#print axioms cstr
end SysvHash
