import WasmArithmetic
import Reframe

/-! A payload can map only bytes at or past its old payload start.
A field moves with its *named* body even when the old address lies
inside another body. Both paths use checked arithmetic. -/
open Aeneas Aeneas.Std Result reframe
namespace Wasm.Reframe

def address (n : Nat) : Option Nat := if n < 2^64 then some n else none

def payload (s : Section) (q : OldOffset) :=
  if s.old.payload.val ≤ q.val
    then address (s.new.payload.val + (q.val - s.old.payload.val))
    else none

def fieldPosition (m : Layout) (b : Body) (f : Field) :=
  address (m.code_base.val + b.offset.val + f.offset.val)

def moved (s : Section) (q : OldOffset) :=
  (Std.U64.checked_sub q s.old.payload).bind (Std.U64.checked_add s.new.payload)

def shifted (m : Layout) (b : Body) (f : Field) :=
  (Std.U64.checked_add m.code_base b.offset).bind fun x => Std.U64.checked_add x f.offset

theorem add (x y : Std.U64) :
    (Std.U64.checked_add x y).map UScalar.val = address (x.val + y.val) := by
  rcases Room.sum x y with ⟨h,ge⟩|⟨z,h,eq⟩
  · simp [h,address]; exact ge
  · have lt : x.val + y.val < 2^64 := by rw [← eq]; scalar_tac
    simp [h,address,eq]; exact lt

theorem move (s : Section) (q : OldOffset) : (moved s q).map UScalar.val = payload s q := by
  rcases Room.difference q s.old.payload with ⟨h,lt⟩|⟨z,h,eq⟩
  · simp [moved,h,payload,Nat.not_le.mpr lt]
  · have le : s.old.payload.val ≤ q.val := by omega
    simp only [moved,h,Option.bind_some,add,payload,ite_eq_left le]
    rw [show q.val - s.old.payload.val = z.val by omega]

theorem shift (m : Layout) (b : Body) (f : Field) :
    (shifted m b f).map UScalar.val = fieldPosition m b f := by
  rcases Room.sum m.code_base b.offset with ⟨h,ge⟩|⟨z,h,eq⟩
  · simp [shifted,h,fieldPosition,address]; omega
  · simp [shifted,h,add,eq,fieldPosition]

end Wasm.Reframe
