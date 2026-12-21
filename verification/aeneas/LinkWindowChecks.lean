import LinkWindowHistory

/-! Change individual instructions of the real data table. A swapped
branch or stale bound must not project to the certified rule. -/
namespace LinkPatch.Extracted
open Aeneas.Control Control_bald_output_patch_windows

private def edit (pc : Nat) (place : String) (v : Data.Rhs) :=
  let row := (data_fn_copy.row? pc).getD []
  data_fn_copy.withRow pc (row.map fun w =>
    if w.place == place then {w with value := v} else w)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

-- Reuse the protected start instead of stepping over the relocation.
example : decode fn_copy (edit 26 "_54" (.use (.copy "_32.start" .usize))) =
    some {normal with copied := .first, skipped := .first} := by decide +kernel

-- Only the source range is damaged. The destination is unchanged.
example : decode fn_copy (edit 22 "_52" (.use (.copy "_33" .usize))) =
    some {normal with window.src.lo := .first} := by decide +kernel

-- Lose the final copy even when the last window stops before the end.
example : decode fn_copy (edit 10 "_57" (.use (.copy "_23" .usize))) =
    some {normal with tail.test := (.cursor,.cursor)} := by decide +kernel

private def wrongExit :=
  fn_copy.modify 19 fun b => b.map fun test =>
    {test with exit := .switch (.value "move _34") [("true",25),("false",20)] none}

example : decode wrongExit data_fn_copy = none := by decide +kernel

end LinkPatch.Extracted
