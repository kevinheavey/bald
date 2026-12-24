import UndefinedDiagnose

/-! A name that nothing defines, in an ordinary GNU link. -/
open Aeneas Aeneas.Std Result bald_undefined_diagnose
namespace VerdictCases

/-- 0: accepted, 1: only dropped sections use it, 2: used without a strong reference, 3: an error, 4: a warning or report -/
def shown (r : Result verdict.Verdict) : Option Nat := match r.match with
  | .ok .Accepted => some 0
  | .ok .Dropped => some 1
  | .ok (.Unrooted _) => some 2
  | .ok (.Undefined _ .Fail) => some 3
  | .ok (.Undefined _ _) => some 4
  | _ => none

/-- A strong reference from file 0 that no section has any more, and one that a live section has. -/
def VerdictLive : List (Option Nat) := [none, some 0#usize].map fun live =>
  shown (verdict.judge ⟨false, false, false, .Default, .Fail⟩ ⟨0#u8, false, false⟩ ⟨live, false⟩ (some (.File 0#u32)))

end VerdictCases
