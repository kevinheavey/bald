import Decision
import Operands
import Control_bald_layout_user_placement
import Control_bald_layout_script_segments
import Control_bald_layout_script_output
import DynPlaceMir

/-! Each decision follows a production region to its next operation,
assignment or loop boundary. The successful page calculations have separate
functional proofs in DynPlaceMath and DynPlaceRefines. SectionStep proves
the placement of one section. -/
open Observe Aeneas.Control.Data Relr.Dynamic.Place.Mir
open Control_bald_layout_user_placement
open Control_bald_layout_script_segments Control_bald_layout_script_output

namespace PlaceFlow

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def packing (t : Table) := writes t [
  (23,"_25",.binary .le (.move "_26" .u64) (.move "_27" .u64)),
  (24,"_34",.binary (.mul .panic) (.copy "_33" .u64) (.int .u64 2)),
  (24,"_35",.binary (.add .panic) (.copy "_31" .u64) (.copy "_32" .u64)),
  (24,"_28",.binary .lt (.move "_29" .u64) (.move "_30" .u64))]

theorem offsets :
    packing data_fn_physical &&
    writes data_fn_declared [(2,"_9",.call "core::cmp::impls::{impl core::cmp::Ord for u128}::max"
      [.move "_10" .u128,.move "_13" .u128])] &&
    writes data_fn_advance [(3,"_8",.binary (.add .panic) (.copy "_3" .u128) (.copy "_6" .u128)),
      (3,"(*_2)",.use (.move "_8" .u128))] := by decide +kernel

def headers : IO Unit := do
  require fn_extent [(0,"::is_tbss"), (1,"~(move _3)"), (1,"::then_some")]
  sequences "load extent" fn_declared 1 (fun b => [(8,arm (b 0) "*" "Some")])
    (fun b => if advance 4 3 0 (b 0) == 0 then [] else [7])
    [(9,"::advance",7)] {entry := 7,stop := [12]} [8]
  decisions "congruent" fn_skew 1 (fun b => [(0,bit (b 0))])
    (fun b => skew 2 (if b 0 then 3 else 1) 4)
    [(1,"copy _15",3),(2,"panic.+",5)] {} [0]
  sequences "new segment" fn_segment 2 (fun b => [(1,bit (b 0)),(16,bit (b 1)),
      (4,"Continue"),(7,"Continue"),(20,"Continue"),(25,"Continue")])
    (fun b => if b 0 then ["align","align"] else if b 1 then ["skew"] else ["move","skew"])
    [(2,"::checked_align_up_pow2","align"),(5,"::checked_align_up_pow2","align"),
     (18,"::checked_add","move"),(22,"::wrapping_sub","skew")] {} [1,16]
  decisions "physical image base" fn_physical 3
    (fun b => [(22,bit (b 0)),(23,bit (b 1)),(24,bit (b 2))])
    (fun b => inPlace (b 0) 4 (if b 1 then if b 2 then 7 else 8 else 3) 2)
    [(25,".vaddr",true),(28,"const false",false)] {entry := 22,stop := [29]} [22,23,24]
  rejectChanges data_fn_physical packing [
    (24,"_34",.binary (.mul .panic) (.copy "_33" .u64) (.int .u64 1))]

end PlaceFlow

def main : IO Unit := do
  PlaceFlow.headers
  IO.println "Checked segment and image decisions and 7 reversed branches."
