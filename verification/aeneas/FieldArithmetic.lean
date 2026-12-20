import Operands

/-! The reference expression is evaluated in ℤ. A 32-bit displacement
has to fit *after* ELF64 wraparound, even at a signed endpoint. -/
open Aeneas Aeneas.Std Result
namespace Evidence.Field

def word (n : Int) : Nat := (n % 18446744073709551616).toNat

def sign (n : Nat) : Int :=
  if n < 2147483648 then n else (n : Int) - 4294967296

def Fits (signed : Bool) (n : Nat) : Prop :=
  if signed then n < 2147483648 ∨ 18446744071562067968 ≤ n else n < 4294967296

def Narrow (signed : Bool) (value : Int) (observed : Nat) : Prop :=
  Fits signed (word value) ∧ observed = word value % 4294967296

theorem narrowWord (n : Int) (b : Bool) (x : Nat) (h : x < 4294967296) :
    word n = word (if b then sign x else (x : Int)) ↔ Narrow b n x := by
  cases b <;> simp only [Narrow, Fits, sign, word, Bool.false_eq_true, ite_false, ite_true]
  · omega
  split <;> omega

theorem recover (s : Std.U64) (p a raw : Int) :
    word (p - a + raw) = s.val ↔ word ((s.val : Int) + a - p) = word raw := by
  have h : s.val < 18446744073709551616 := by scalar_tac
  unfold word
  omega

theorem cast (x : Std.I64) : (IScalar.hcast .U64 x).val = word x.val := by
  rw [IScalar.hcast_val_eq]; rfl

theorem minus (x y : Std.U64) :
    (core.num.U64.wrapping_sub x y).val = word ((x.val : Int) - y.val) := by
  have h : y.val < 18446744073709551616 := by scalar_tac
  rw [core.num.U64.wrapping_sub_val_eq]
  rw [UScalar.size_def]
  change (x.val + (18446744073709551616 - y.val)) % 18446744073709551616 = _
  unfold word
  omega

theorem origin (p : Std.U64) (a : Std.I64) :
    (core.num.U64.wrapping_sub p (IScalar.hcast .U64 a)).val = word ((p.val : Int) - a.val) := by
  rw [minus,cast]
  unfold word
  omega

theorem displaced (p : Std.U64) (a d : Std.I64) :
    (Std.U64.wrapping_add_signed (core.num.U64.wrapping_sub p (IScalar.hcast .U64 a)) d).val =
      word ((p.val : Int) - a.val + d.val) := by
  rw [Std.U64.wrapping_add_signed, UScalar.wrapping_add_signed_val_eq,origin]
  rw [UScalar.size_def]
  change word ((word ((p.val : Int) - a.val) : Int) + d.val) = _
  unfold word
  omega

theorem relative (p : Std.U64) (a : Std.I64) (x : Std.U64) :
    (core.num.U64.wrapping_add (core.num.U64.wrapping_sub p (IScalar.hcast .U64 a)) x).val =
      word ((p.val : Int) - a.val + x.val) := by
  rw [core.num.U64.wrapping_add_val_eq,origin]
  rw [UScalar.size_def]
  change (word ((p.val : Int) - a.val) + x.val) % 18446744073709551616 = _
  unfold word
  omega

theorem absolute (x : Std.U64) (a : Std.I64) (raw : Int) (eq : x.val = word raw) :
    (core.num.U64.wrapping_sub x (IScalar.hcast .U64 a)).val = word (0 - a.val + raw) := by
  rw [origin,eq]
  unfold word
  omega

end Evidence.Field
