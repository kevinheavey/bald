import IdentLength
import WireBits

open Aeneas Aeneas.Std Result ident Wasm.Wire
namespace Wasm.Identifier

def shifted (n : Std.U32) (i : Nat) : Std.U32 := ⟨n.bv >>> i⟩

theorem value (n : Std.U32) (i : Nat) : (shifted n i).val = n.val / 2^i := by
  rw [← Nat.shiftRight_eq_div_pow]
  exact BitVec.toNat_ushiftRight n.bv i

theorem shift7 (n : Std.U32) :
    n >>> 7#i32 = ok (shifted n 7) ∧
    Std.U32.wrapping_shr n (IScalar.hcast .U32 7#i32) = shifted n 7 :=
  ⟨rfl,rfl⟩

theorem shift14 (n : Std.U32) :
    n >>> 14#i32 = ok (shifted n 14) ∧
    Std.U32.wrapping_shr n (IScalar.hcast .U32 14#i32) = shifted n 14 :=
  ⟨rfl,rfl⟩

theorem shift21 (n : Std.U32) :
    n >>> 21#i32 = ok (shifted n 21) ∧
    Std.U32.wrapping_shr n (IScalar.hcast .U32 21#i32) = shifted n 21 :=
  ⟨rfl,rfl⟩

theorem shift28 (n : Std.U32) :
    n >>> 28#i32 = ok (shifted n 28) ∧
    Std.U32.wrapping_shr n (IScalar.hcast .U32 28#i32) = shifted n 28 :=
  ⟨rfl,rfl⟩

theorem withFlag (x : Std.U32) :
    UScalar.cast .U8 x ||| 128#u8 = part x.val true := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_or,UScalar.cast_val_eq,partVal]
  exact topBit _

theorem withoutFlag (x : Std.U32) (small : x.val < 128) :
    UScalar.cast .U8 x = part x.val false := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq,partVal,UScalarTy.U8_numBits_eq]
  simp [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (by omega : x.val < 256)]

theorem clear (n : Nat) (b : Bool) : part n b &&& 127#u8 = part n false := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and]
  change (part n b).val &&& (2^7 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  cases b <;> simp [partVal]

abbrev Five := Array Std.U8 5#usize

def groups (n : Nat) : Five :=
  Array.make 5#usize [part n true, part (n/128) true, part (n/16384) true,
    part (n/2097152) true, part (n/268435456) false]

theorem atGroup (n i : Nat) (bound : i < 5) :
    (groups n).val[i]? = some (part (n / 128 ^ i) (decide (i < 4))) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [groups]

def patched (a : Five) (i : Std.Usize) : Result Five := do
  let x ← Array.index_usize a i
  Array.update a i (x &&& 127#u8)

theorem patch (n : Std.U32) (i : Std.Usize) (hi : i.val+1 = (leb n.val).length) :
    ∃ a, patched (groups n.val) i = ok a ∧
      a.val.take (leb n.val).length = leb n.val := by
  have bound := short32 n
  have inside : i.val < 5 := by omega
  have index : i.val < (groups n.val).length := by simpa [groups]
  obtain ⟨x,read,hx⟩ := returned (Array.index_usize_spec _ _ index)
  obtain ⟨a,write,ha⟩ := returned (Array.update_spec _ _ (x &&& 127#u8) index)
  refine ⟨a, by simp only [patched,read,bind_ok,write],?_⟩
  rw [ha,Array.set_val_eq]
  have val := atGroup n.val i.val inside
  rw [List.getElem?_eq_getElem index,Option.some.injEq] at val
  rw [hx,val,clear]
  apply List.ext_getElem?
  intro j
  by_cases h : j < (leb n.val).length
  · rw [position _ _ h,List.getElem?_take_of_lt h,List.getElem?_set]
    by_cases eq : i.val = j
    · subst j; simp [hi,groups,inside]
    · rw [atGroup _ j (by omega)]
      simp [eq,show j < 4 by omega,show j+1 < (leb n.val).length by omega]
  · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]

#print axioms patch

end Wasm.Identifier
