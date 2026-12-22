import LinkWindowDriverControl

/-! Change the actual data and edges, including the no-write paths. -/
namespace LinkPatch.Driver
open Aeneas.Control Control_bald_output_patch_windows

private def changeRow (t : Data.Table) (pc : Nat) (place : String) (v : Data.Rhs) :=
  t.withRow pc (((t.row? pc).getD []).map fun w =>
    if w.place == place then {w with value := v} else w)

private def edit (pc : Nat) (place : String) (v : Data.Rhs) :=
  {driver with data := changeRow driver.data pc place v}

private def redirect (pc : Nat) (edge : Exit) :=
  {driver with ctrl := fn_parallel.modify pc fun b => b.map fun (x : Aeneas.Control.Block) =>
    {x with exit := edge}}

-- Change the number of workers needed or forget the early return.
#guard gate (edit 8 "_10" (.binary .lt (.move "_11" .usize) (.int .usize 3))) == some 3
#guard (refuses (edit 10 "_0" (.use (.bool true)))).isNone

-- Include empty patches, reverse the slot test, or forget the accumulated total.
#guard (filter (redirect 85 (branch "_50" 87 86))).isNone
#guard (filter (redirect 64 (branch "_25" 66 65))).isNone
#guard (filter (edit 83 "_15" (.use (.int .usize 0)))).isNone

-- Skip the overlap exit, use the start for both endpoints, carry the
-- old cursor, or keep the borrow handed out to the worker.
#guard (prepare (redirect 25 (branch "_65" 27 26))).isNone
#guard (partition (edit 46 "_93" (.use (.copy "_84.start" .usize)))).isNone
#guard (partition (edit 48 "_100" (.use (.copy "_84.start" .usize)))).isNone
#guard (partition (edit 47 "_88" (.use (.move "_89.0" .other)))).isNone

-- Wrong sort key and wrong neighbor. Only the closure changes.
#guard (closure ⟨fn_key,changeRow data_fn_key 2 "_0" (.use (.copy "_4.end" .usize))⟩
  2 .keyArg .key).isNone
#guard (closure ⟨fn_overlap,changeRow data_fn_overlap 2 "_12" (.use (.int .usize 0))⟩
  4 .pairArg .conflict).isNone

end LinkPatch.Driver
