import LinkLayoutCore

-- Static writer contract shared with the Aeneas refinement proof.
namespace LinkRepair.Mir
open LinkLayout Relr.Store

def fitsUnsigned (x : Int) := decide (0 ≤ signed64 x ∧ signed64 x < 4294967296)

def fitsSigned (x : Int) := decide (-2147483648 ≤ signed64 x ∧ signed64 x < 2147483648)

/-- The section starts at file offset loc, virtual address base.
An error yields no store. The static paths request no dynamic relocation. -/
def run (kind : Kind) (loc len base offset symbol : Nat) (addend : Int) : Option Write :=
  let place := ((base : Int) + offset) % modulus
  let target := (symbol : Int)
  let sap := ((target + addend) % modulus - place) % modulus
  let word := (target + addend) % modulus
  let absolute := (target + addend) % modulus
  let emit := fun (width : Nat) (be fits : Bool) (x : Int) =>
    if fits && decide (offset + width ≤ len) then
      some (Relr.FileHistory.word width be (loc + offset) (x % (256 ^ width : Int)).toNat)
    else none
  match kind with
  | .abs64 | .size64 => emit 8 false true absolute
  | .pc32 => emit 4 false (fitsSigned sap) sap
  | .plt32 => emit 4 false (fitsSigned sap) sap
  | .abs32 | .size32 => emit 4 false (fitsUnsigned word) word
  | .signed32 => emit 4 false (fitsSigned word) word
  | .pc64 => emit 8 false true sap
  | .abs8 => emit 1 false (Form.bits8.admit word) word
  | .abs16 => emit 2 false (Form.bits16.admit word) word
  | .pc8 => emit 1 false (Form.rel8.admit sap) sap
  | .pc16 => emit 2 false (Form.rel16.admit sap) sap
  | .literal => none

end LinkRepair.Mir
