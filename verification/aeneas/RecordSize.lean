import Aeneas.Std.Array.Array
import Mathlib.Data.Fin.Embedding
import Mathlib.Logic.Equiv.Fin.Basic

/-! The ELF records have no padding and every bit pattern is a value. Count the values
from their fields. This distinguishes sizes even though `size_of` gets no dictionary. -/
open Aeneas Aeneas.Std Aeneas.Data.ListN
namespace RecordSize
noncomputable section

def Fits (T : Type) (bytes : Nat) : Prop := Nonempty (T ≃ Fin (256 ^ bytes))

theorem unique {A B : Type} {m n : Nat} (a : Fits A m) (b : Fits B n) (h : A = B) : m = n := by
  subst B
  obtain ⟨f⟩ := a
  obtain ⟨g⟩ := b
  exact (Nat.pow_right_inj (by decide : 1 < 256)).mp (Fin.equiv_iff_eq.mp ⟨f.symm.trans g⟩)

class Count (T : Type) where
  values : Nat
  index : T ≃ Fin values

instance (t : UScalarTy) : Count (UScalar t) where
  values := 2 ^ t.numBits
  index := ⟨fun x => x.bv.toFin, fun i => ⟨⟨i⟩⟩, fun _ => rfl, fun _ => rfl⟩

instance (t : IScalarTy) : Count (IScalar t) where
  values := 2 ^ t.numBits
  index := ⟨fun x => x.bv.toFin, fun i => ⟨⟨i⟩⟩, fun _ => rfl, fun _ => rfl⟩

instance {A B : Type} [a : Count A] [b : Count B] : Count (A × B) where
  values := a.values * b.values
  index := (Equiv.prodCongr a.index b.index).trans finProdFinEquiv

private def bytes (n : Nat) : ListN Std.U8 n ≃ Fin (256 ^ n) := by
  induction n with
  | zero => exact ⟨fun _ => 0, fun _ => .nil, by intro l; cases l; rfl, fun i => Subsingleton.elim (α := Fin 1) _ _⟩
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    let split : ListN Std.U8 (n+1) ≃ Std.U8 × ListN Std.U8 n :=
      ⟨fun (.cons x xs) => (x,xs), fun p => .cons p.1 p.2, by intro l; cases l; rfl, fun _ => rfl⟩
    exact split.trans ((Equiv.prodCongr Count.index ih).trans finProdFinEquiv)

instance (n : Std.Usize) : Count (Std.Array Std.U8 n) where
  values := 256 ^ n.val
  index := (show Std.Array Std.U8 n ≃ ListN Std.U8 n.val from
    ⟨fun a => a.list, fun l => ⟨l⟩, fun _ => rfl, fun _ => rfl⟩).trans (bytes n.val)

theorem fields {T P : Type} {n : Nat} (unpack : T → P) (pack : P → T)
    (left : Function.LeftInverse pack unpack) (right : Function.RightInverse pack unpack)
    [c : Count P] (size : c.values = 256 ^ n) : Fits T n := by
  unfold Fits
  rw [← size]
  exact ⟨(show T ≃ P from ⟨unpack,pack,left,right⟩).trans c.index⟩

macro "count_fields " x:ident "," xs:ident,+ : tactic =>
  `(tactic| exact RecordSize.fields (fun ⟨$x,$xs,*⟩ => ($x,$xs,*)) (fun ⟨$x,$xs,*⟩ => ⟨$x,$xs,*⟩)
      (fun _ => rfl) (fun _ => rfl) rfl)

end
end RecordSize
