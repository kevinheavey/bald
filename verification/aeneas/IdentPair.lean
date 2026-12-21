import IdentDigit

open Aeneas Aeneas.Std Result ident
namespace Wasm.Identifier

def high (x : Std.U8) : Std.U8 := ⟨x.bv <<< 4⟩

theorem byFour (x : Std.U8) :
    x <<< 4#i32 = ok (high x) ∧
    Std.U8.wrapping_shl x (IScalar.hcast .U32 4#i32) = high x :=
  ⟨rfl,rfl⟩

theorem join (a b : Nat) (ha : a < 16) (hb : b < 16) :
    (high (byteOf a) ||| byteOf b) = byteOf (16*a+b) := by
  have top : (high (byteOf a)).val = 16 * a := by
    change ((byteOf a).bv <<< 4).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    change ((byteOf a).val * 2^4) % 2^8 = _
    rw [byteVal a (by omega)]
    omega
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_or,top,byteVal b (by omega),byteVal _ (by omega)]
  exact (Nat.two_pow_add_eq_or_of_lt (i := 4) hb a).symm

def pair (x y : Std.U8) : Option Std.U8 := do
  let a ← nibble x
  let b ← nibble y
  some (byteOf (16*a+b))

theorem single (s : Slice Std.U8) (x : Std.U8) (h : s.val = [x]) :
    hex_pair s = ok ((nibble x).map byteOf) := by
  have first : Slice.index_usize s 0#usize = ok x := by simp [Slice.index_usize,h]
  have short : Slice.len s ≠ 2#usize := by
    intro eq
    have := congrArg UScalar.val eq
    simp [h] at this
  simp only [hex_pair,first,bind_ok,digit]
  cases hx : nibble x <;>
    simp [core.option.Try.branch,short,core.option.FromResidual.from_residual]

theorem double (s : Slice Std.U8) (x y : Std.U8) (h : s.val = [x,y]) :
    hex_pair s = ok (pair x y) := by
  have first : Slice.index_usize s 0#usize = ok x := by simp [Slice.index_usize,h]
  have second : Slice.index_usize s 1#usize = ok y := by simp [Slice.index_usize,h]
  have full : Slice.len s = 2#usize := by apply UScalar.eq_of_val_eq; simp [h]
  simp only [hex_pair,first,bind_ok,digit,pair]
  cases hx : nibble x with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual]
  | some a =>
    cases hy : nibble y with
    | none =>
      simp [core.option.Try.branch,full,byFour,lift,second,hy,
        core.option.FromResidual.from_residual]
    | some b =>
      simp [core.option.Try.branch,full,byFour,lift,second,hy,
        join a b (valid hx) (valid hy)]

#print axioms single
#print axioms double

end Wasm.Identifier
