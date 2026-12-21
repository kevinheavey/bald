import LinkCutControl

/-! Perturb three different stages of the producer. A stale offset
must appear in the decoded fields. A bad update or wrong exit edge
cannot have the nested cursor semantics. -/
namespace LinkPatch.Relax.Extracted
open Aeneas.Control Control_bald_input_patch_spans

private def stale :=
  let row := (data_fn_copies.row? 24).getD []
  data_fn_copies.withRow 24 (row.map fun w =>
    if w.place == "_44" then {w with value := .use (.copy "_9" .usize)} else w)

private def lost :=
  let row := (data_fn_copies.row? 47).getD []
  data_fn_copies.withRow 47 (row.map fun w =>
    if w.place == "_10" then {w with value := .use (.copy "_9" .usize)} else w)

private def swapped :=
  fn_copies.modify 33 fun b => b.map fun test =>
    {test with exit := .switch (.value "move _63") [("true",35),("false",34)] none}

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

example : decode fn_copies stale = some ⟨.first,.limit,.first⟩ := by decide +kernel
example : decode fn_copies lost = none := by decide +kernel
example : decode swapped data_fn_copies = none := by decide +kernel

end LinkPatch.Relax.Extracted
