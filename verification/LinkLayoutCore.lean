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
  | abs8 | abs16 | pc8 | pc16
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
  | byte | unsigned | signed | wide | bits8 | bits16 | rel8 | rel16
  deriving DecidableEq

def Kind.isSize : Kind → Bool
  | .size32 | .size64 => true
  | _ => false

def Kind.form : Kind → Form
  | .literal => .byte
  | .abs32 | .size32 => .unsigned
  | .pc32 | .plt32 | .signed32 => .signed
  | .abs64 | .pc64 | .size64 => .wide
  | .abs8 => .bits8
  | .abs16 => .bits16
  | .pc8 => .rel8
  | .pc16 => .rel16

def Form.width : Form → Nat
  | .byte | .bits8 | .rel8 => 1
  | .bits16 | .rel16 => 2
  | .wide => 8
  | .unsigned | .signed => 4

def Field.width (f : Field) := f.kind.form.width

def Field.base (f : Field) : Int :=
  match f.kind with
  | .pc8 | .pc16 | .pc32 | .plt32 | .pc64 => f.place
  | _ => 0

def Field.expression (f : Field) : Int := (f.target : Int) + f.addend - f.base

abbrev modulus : Int := 18446744073709551616

def signed64 (x : Int) :=
  if x % modulus < 9223372036854775808 then x % modulus else x % modulus - modulus

def Form.admit : Form → Int → Bool
  | .byte, x => decide (0 ≤ x ∧ x < 256)
  | .bits8, x => decide (-128 ≤ signed64 x ∧ signed64 x < 256)
  | .bits16, x => decide (-32768 ≤ signed64 x ∧ signed64 x < 65536)
  | .rel8, x => decide (-128 ≤ signed64 x ∧ signed64 x < 128)
  | .rel16, x => decide (-32768 ≤ signed64 x ∧ signed64 x < 32768)
  | .unsigned, x => decide (x % modulus < 4294967296)
  | .signed, x => decide (-2147483648 ≤ signed64 x ∧ signed64 x < 2147483648)
  | .wide, _ => true

def Form.bits (k : Form) (x : Int) : Nat := (x % (256 ^ k.width : Int)).toNat

def Form.extend (k : Form) (x : Nat) : Int :=
  if k = .signed ∧ x ≥ 2147483648 then (x : Int) - 4294967296
  else if k = .rel8 ∧ x ≥ 128 then (x : Int) - 256
  else if k = .rel16 ∧ x ≥ 32768 then (x : Int) - 65536
  else x

/-- The absolute byte and halfword encodings permit both signed and
unsigned operands. The input determines the interpretation. For example,
255 and -1 both encode as ff. A PC-relative field is always signed. -/
def Form.mixed : Form → Bool
  | .bits8 | .bits16 => true
  | _ => false

def Form.negative (k : Form) (x : Int) := k.mixed && decide (signed64 x < 0)

def Form.decode (k : Form) (negative : Bool) (raw : Nat) : Int :=
  if negative then (raw : Int) - 256 ^ k.width else k.extend raw

def Field.negative (f : Field) := f.kind.form.negative f.expression

end LinkLayout
