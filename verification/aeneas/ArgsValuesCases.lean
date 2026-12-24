import ArgsValues

/-! The operands at the edges of 64 bits. -/
open Aeneas Aeneas.Std Result bald_args_values
namespace ArgsValuesCases

/-- The address for LLD and for GNU ld. -/
def address (text : Str) : Option (Option Nat × Option Nat) :=
  let one (lld : Bool) := do
    let r ← parse_section_address text lld
    ok (match r with | .Ok v => some v.val | .Err _ => none)
  match (do let a ← one true; let b ← one false; ok (a,b)).match with
  | .ok r => some r
  | _ => none

def AddressNegative := address (toStr "-ffffffffffffffff")
def AddressOverflow := address (toStr "10000000000000000")
def AddressSpace := address (toStr " 0X10")
def AddressEmpty := address (toStr "")

end ArgsValuesCases
