import DriverProductionOutcomeControl
import Control_bald_input_cache_state

/-! No side outputs on the ordinary invocation. The native driver passes
protection::needed to protection::transaction. A disabled cache has no
session on which Option::and_then could invoke invariant_error. -/
namespace DriverProductionOutcome
open Control_bald_driver_reports Control_bald_input_cache_state

/-- All side-file requests are absent, including the platform-specific
ones, and the personality is not lld-link. Follow the short circuits
rather than assuming which transaction the driver has constructed. -/
def protection : Option Bool := do
  let pcs ← walk fn_needed (fun _ => .arm "false") 64 0
  let writes := pcs.flatMap (ops fn_needed)
  match writes.getLast? with
  | some (.assign "_0" "const false") => some false
  | some (.assign "_0" "const true") => some true
  | _ => none

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem unguarded : protection = some false := by rfl

theorem defaultTransaction :
    (protection.bind fun protect =>
      walk fn_transaction (fun _ => .arm (if protect then "true" else "false")) 4 0) =
        some [0,3,4] ∧
    ops fn_transaction 0 = [.assign "_4" "copy _3"] ∧
    ops fn_transaction 3 = [.call "_0"
      "bald_output_io::{impl core::default::Default for bald_output_io::OutputTransaction}::default()"] := by
  rw [unguarded]
  exact ⟨rfl,rfl,rfl⟩

/-- Reify the Option returned by and_then. The session and its invariant
check need no implementation on the disabled-cache route. -/
def validate {α ε : Type} (session : Option α) (check : α → Option ε) : Option Bool := do
  let arm := if (session.bind check).isSome then "core::option::Option::Some"
             else "core::option::Option::None"
  let pcs ← walk fn_validate (fun _ => .arm arm) 4 0
  match (pcs.flatMap (ops fn_validate)).getLast? with
  | some (.assign "_0" "core::result::Result::Ok { _0: move _6 }") => some true
  | some (.assign "_0" "core::result::Result::Err { _0: move _5 }") => some false
  | _ => none

theorem validation {α ε : Type} (session : Option α) (check : α → Option ε) :
    validate session check = some (session.bind check).isNone := by
  unfold validate
  cases session.bind check <;> rfl

theorem noCache {α ε : Type} (check : α → Option ε) : validate none check = some true := by
  rw [validation]
  rfl

#print axioms unguarded
#print axioms defaultTransaction
#print axioms validation
#print axioms noCache
end DriverProductionOutcome
