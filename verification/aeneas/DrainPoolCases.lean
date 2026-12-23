import ResolveExtractSpeculate

/-! Work for a pool. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_speculate
namespace DrainPoolCases

private def seven : core.ops.function.FnOnce Unit bald_par.Par Nat := { call_once := fun _ _ => ok 7 }

def OnPool : Option Nat :=
  match (on_drain_pool seven .alone (some (show Unit from ())) ()).match with
  | .ok out => some out
  | _ => none

end DrainPoolCases
