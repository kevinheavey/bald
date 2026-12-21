import LimitPages

/-! Format checks are separate from field diagnostics. A layout may
require more memory than a command line request may specify. -/
open Aeneas Aeneas.Std Result limits
namespace Wasm.Limits

def cap : Growth → Option Std.U64
  | .Unbounded => none
  | .Bounded n | .Shared n => some n

def explicit : Maximum → Option Std.U64
  | .Bytes n => some (bytes n)
  | _ => none

def saturated (n p : Std.U64) := Std.U64.saturating_mul n p

def shortfall (i p : Std.U64) (m : Maximum) : LimitError :=
  match explicit m with
  | none => .InitialExceedsMaximum
  | some _ => .MaximumTooSmall (saturated i p)

def format (b : PageBounds) (i : Std.U64) (m : Maximum) (g : Growth) : Checked Unit :=
  let last := saturated b.encodable b.page
  if b.encodable.val < i.val then .Err (.InitialTooLarge last)
  else if (explicit m).any (fun x => b.encodable.val < x.val / b.page.val) then
    .Err (.MaximumTooLarge last)
  else if (cap g).any (fun n => n.val < i.val) then
    .Err (shortfall i b.page m)
  else .Ok ()

theorem formatCheck (b : PageBounds) (hp : 0 < b.page.val) (i : Std.U64)
    (m : Maximum) (g : Growth) :
    PageBounds.check_format b i m g = ok (format b i m g) := by
  cases m <;> cases g <;>
    simp [PageBounds.check_format,divide _ _ hp,divided,format,
      explicit,shortfall,cap,saturated,lift,apply_ite ok]

#print axioms formatCheck
end Wasm.Limits
