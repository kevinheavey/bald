import LinkDecisionControl

/-! Perturb one instruction at a time in the extracted control
graphs. The limit is computed, and the loop edges and gap operands
must match before the checked scan can be used. -/
namespace LinkPatch.Comparison
open Aeneas.Control Control_bald_input_patch_compare

private def stale :=
  let row := (data_fn_gaps.row? 43).getD []
  data_fn_gaps.withRow 43 (row.map fun w =>
    if w.place == "_105" then {w with value := .use (.copy "_74" .usize)} else w)

private def swapped :=
  fn_matches.modify 26 fun b => b.map fun test =>
    {test with exit := .switch (.value "move _58") [("true",28),("false",27)] none}

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

example : bounded fn_gaps (data_fn_gaps.withRow 38
    [⟨"_97", .binary .eq (.move "_98" .usize) (.int .usize 9)⟩]) = some 9 := by decide +kernel

example : bounded fn_gaps stale = none := by decide +kernel
example : boolean swapped data_fn_matches = none := by decide +kernel

end LinkPatch.Comparison
