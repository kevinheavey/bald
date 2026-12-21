import Bitmap
import MarkPeel
import MarkArithmetic

/-! Check the production inner loop and its monitored copy. The copy
asserts that every push stays within the original reserve. -/
open Aeneas Aeneas.Std Result bitmap alloc.vec
namespace Wasm.Marks

def pushStep (watch : Bool) (cap r start : Std.Usize) (v : Output) (w : Std.U64) :=
  if watch then Reachable.audit_bits_loop0_loop0_loop0.body cap r start v w
  else Reachable.materialize_bits_loop0_loop0_loop0.body r start v w

def shrink (w : Std.U64) := asWord (clear w.bv)

theorem decrement (w : Std.U64) (nz : w.bv ≠ 0) :
    ∃ d, w - 1#u64 = ok d ∧ w &&& d = shrink w := by
  have positive : 0 < w.val :=
    Nat.pos_of_ne_zero (fun eq => nz (BitVec.eq_of_toNat_eq eq))
  obtain ⟨d,sub,_⟩ := returned (Std.U64.sub_spec (x := w) (y := 1#u64) (by simp; omega))
  refine ⟨d,sub,?_⟩
  rw [← (OverflowMode.sub64 sub).2]
  rfl

theorem stopPush (watch : Bool) (cap r start : Std.Usize) (v : Output) :
    pushStep watch cap r start v 0#u64 = ok (.done v) := by
  cases watch <;> simp [pushStep,Reachable.audit_bits_loop0_loop0_loop0.body,
    Reachable.materialize_bits_loop0_loop0_loop0.body,massert]

theorem emit (watch : Bool) (cap r start : Std.Usize) (v : Output) (w : Std.U64)
    (nz : w.bv ≠ 0) (fits : start.val + first w.bv ≤ Usize.max)
    (space : v.val.length < cap.val) :
    ∃ out, pushStep watch cap r start v w = ok (.cont (out,shrink w)) ∧
      project out = project v ++ [(r.val,start.val + first w.bv)] := by
  let offset := UScalar.cast .Usize (core.num.U64.trailing_zeros w)
  have ov : offset.val = first w.bv := scalarFirst w nz
  obtain ⟨j,add,jv⟩ := returned (Std.Usize.add_spec (x := start) (y := offset) (by omega))
  obtain ⟨out,push,items⟩ := returned (Vec.push_spec v (r,j) (by scalar_tac))
  obtain ⟨d,sub,clear⟩ := decrement w nz
  have yes : (w != 0#u64) = true := bne_iff_ne.mpr (fun eq => nz (congrArg UScalar.bv eq))
  have spare : v.len < cap := by simpa using space
  refine ⟨out,?_,by simp [project,items,point,jv,ov]⟩
  dsimp only [offset] at add
  cases watch <;>
    simp only [pushStep,Reachable.audit_bits_loop0_loop0_loop0.body,
      Reachable.materialize_bits_loop0_loop0_loop0.body,yes,spare,
      Bool.false_eq_true,decide_true,Bool.or_true,massert,↓reduceIte,lift,bind_ok,
      OverflowMode.addSize add,push,OverflowMode.sub64 sub,clear]

#print axioms decrement
#print axioms stopPush
#print axioms emit
end Wasm.Marks
