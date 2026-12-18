import Decision
import Control_bald_output_retain

/-! Ensure the functional slice's metadata, store and comparison boundaries
are the ones used at the production call sites on Linux. -/
open Aeneas.Control Observe Control_bald_output_retain

def main : IO Unit := do
  require fn_stat [(0, "::metadata"), (1, "::ok"), (2, "::filter"), (2, "::is_file"),
    (3, "::branch"), (5, "::metadata_stamp")]
  decisions "regular metadata" fn_stat 1 (fun b => [(4, residual (b 0))])
    (fun b => !b 0)
    [(6, "Option::Some", true), (7, "::from_residual", false)] {} [4]
  require fn_stamp [(0, "::metadata_identity"), (1, "const 0u8; 40usize"),
    (1, "::change_time_ns"), (2, "::into_iter"), (3, "::enumerate"),
    (6, "::next"), (11, "Order<false>, u64"), (11, "panic.* const 8usize")]
  decisions "stamp loop" fn_stamp 1 (fun b => [(7, arm (b 0) "Some" "None")])
    (fun b => b 0)
    [(11, "::put_at", true), (10, "_0 = copy _4", false)]
    { entry := 6, iteration := true } [7]
  require fn_intact [(0, "const false"), (2, "::stamp"), (3, "::is_some_and")]
  decisions "stamp check enabled" fn_intact 1 (fun b => [(0, bit (b 0))])
    (fun b => !b 0) [(1, "const true", false), (3, "::is_some_and", true)] {} [0]
  require fn_readSaved [(0, "::stamp_path"), (2, "::read_regular"), (3, "::is_ok_and")]
  require fn_compare [(0, "::eq"), (0, "Global, 40usize")]
  IO.println "Checked Linux cache stamp lookup, iteration and byte comparison."
