import RelrStoreCore

/-!
Static x86-64 ELF repair. Coordinates are those of the new placement.
Include any input byte not covered by a relocation as a literal.
Physical file offsets and virtual places may move independently.
-/
namespace LinkLayout

open Relr Relr.Store

inductive Kind where
  | pc32 | plt32 | abs64 | abs32 | signed32 | pc64 | size32 | size64 | literal
  deriving DecidableEq, Repr

structure Field where
  kind : Kind
  file : Nat
  place : Nat
  target : Nat
  addend : Int
  deriving DecidableEq, Repr

structure Image where
  size : Nat
  fields : List Field
  bytes : File

inductive Form where
  | byte | unsigned | signed | wide
  deriving DecidableEq

def Kind.isSize : Kind → Bool
  | .size32 | .size64 => true
  | _ => false

def Kind.form : Kind → Form
  | .literal => .byte
  | .abs32 | .size32 => .unsigned
  | .pc32 | .plt32 | .signed32 => .signed
  | .abs64 | .pc64 | .size64 => .wide

def Form.width : Form → Nat
  | .byte => 1
  | .wide => 8
  | .unsigned | .signed => 4

def Field.width (f : Field) := f.kind.form.width

def Field.base (f : Field) : Int :=
  match f.kind with
  | .pc32 | .plt32 | .pc64 => f.place
  | _ => 0

def Field.expression (f : Field) : Int := (f.target : Int) + f.addend - f.base

abbrev modulus : Int := 18446744073709551616

def signed64 (x : Int) :=
  if x % modulus < 9223372036854775808 then x % modulus else x % modulus - modulus

def Form.admit : Form → Int → Bool
  | .byte, x => decide (0 ≤ x ∧ x < 256)
  | .unsigned, x => decide (x % modulus < 4294967296)
  | .signed, x => decide (-2147483648 ≤ signed64 x ∧ signed64 x < 2147483648)
  | .wide, _ => true

def Form.bits (k : Form) (x : Int) : Nat := (x % (256 ^ k.width : Int)).toNat

def Form.extend (k : Form) (x : Nat) : Int :=
  if k = .signed ∧ x ≥ 2147483648 then (x : Int) - 4294967296 else x

end LinkLayout
