import Decision
import Operands
import Control_bald_layout_builtin_step
import Control_bald_layout_user_placement
import Control_bald_layout_script_segments
import Control_bald_layout_script_output
import DynPlaceMir

/-! Each decision follows a production region to its next operation,
assignment or loop boundary. The successful page calculations have separate
functional proofs in DynPlaceMath and DynPlaceRefines. -/
open Observe Aeneas.Control.Data Relr.Dynamic.Place.Mir
open Control_bald_layout_builtin_step Control_bald_layout_user_placement
open Control_bald_layout_script_segments Control_bald_layout_script_output

namespace PlaceFlow

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def fileOffsets (t : Table) := writes t [
  (3,"_11",.binary .and (.move "_12" .u64) (.read "bald_elf_types::SHF_TLS" .u64)),
  (10,"_20",.binary .and (.move "_21" .u64) (.read "bald_elf_types::SHF_WRITE" .u64)),
  (13,"_24",.binary .eq (.move "_25" .u64) (.int .u64 0)),
  (26,"_35",.binary .and (.move "_36" .u64) (.read "bald_elf_types::SHF_WRITE" .u64)),
  (112,"_158",.use (.copy "(*(*_1).offset)" .u64)),
  (112,"_157",.call "core::num::{u64}::checked_add" [.move "_158" .u64,.move "_159" .u64]),
  (115,"_166",.use (.copy "(*_1).segment_offset" .u64)),
  (115,"_169",.call "core::num::{u64}::checked_sub" [.move "_170" .u64,.move "_171" .u64]),
  (118,"_165",.call "core::num::{u64}::checked_add" [.move "_166" .u64,.move "_167" .u64]),
  (121,"_154",.call "core::cmp::impls::{impl core::cmp::Ord for u64}::max"
    [.move "_155" .u64,.move "_163" .u64]),
  (130,"_196",.use (.copy "_88" .bool)),(134,"_199",.use (.copy "_120" .bool))]

def packing (t : Table) := writes t [
  (23,"_25",.binary .le (.move "_26" .u64) (.move "_27" .u64)),
  (24,"_34",.binary (.mul .panic) (.copy "_33" .u64) (.int .u64 2)),
  (24,"_35",.binary (.add .panic) (.copy "_31" .u64) (.copy "_32" .u64)),
  (24,"_28",.binary .lt (.move "_29" .u64) (.move "_30" .u64))]

theorem offsets :
    fileOffsets data_fn_place && packing data_fn_physical &&
    writes data_fn_declared [(2,"_9",.call "core::cmp::impls::{impl core::cmp::Ord for u128}::max"
      [.move "_10" .u128,.move "_13" .u128])] &&
    writes data_fn_advance [(3,"_8",.binary (.add .panic) (.copy "_3" .u128) (.copy "_6" .u128)),
      (3,"(*_2)",.use (.move "_8" .u128))] := by decide +kernel

def input : IO Unit := do
  decisions "TLS NOBITS" fn_place 1 (fun b => [(3,bit (b 0))])
    (fun b => tbss (b 0) true) [(4,"::is_nobits",true),(6,"const false",false)]
    {entry := 3,stop := [7]} [3]
  let g := [8,9,10,11,13]
  decisions "data gap" fn_place 5 (fun b => g.zipIdx.map fun (pc,i) => (pc,bit (b i)))
    (fun b => gap (b 0) (b 1) (b 2) (b 3) (b 4) 4096)
    [(14,"const 0u64",0),(15,"::get",4096),(21,"const 0u64",0)]
    {entry := 8,stop := [22]} g
  let df := [22,24,25,26,27]
  sequences "first data" fn_place 5 (fun b => df.zipIdx.map fun (pc,i) => (pc,bit (b i)))
    (fun b => if firstData (b 0) (b 1) (b 2) (b 3) (b 4) then [true] else [])
    [(28,"const true",true)] {entry := 22,stop := [29,47]} df
  decisions "removed label" fn_label 1 (fun b => [(0,bit (b 0))])
    (fun b => restore (b 0)) [(1,"::place_inner",true),(7,"::place<",false)]
    {stop := [2]} [0]
  check "file cursor" fn_place [["pad","delta","base","max"]]
    [(112,"::checked_add","pad"), (115,"::checked_sub","delta"),
     (118,"::checked_add","base"), (121,"::max","max")] []
    {entry := 112, stop := [122], choices := [[(114,"Continue"),(117,"Continue"),(120,"Continue")]]}

def relro : IO Unit := do
  decisions "RELRO run" fn_place 2 (fun b => [(68,bit (b 0)),(69,bit (b 1))])
    (fun b => (nextRun (b 0) (b 1) false, nextRun (b 0) (b 1) true))
    [(70,"const true",(true,true)),(71,"previous_relro",(false,true)),
     (73,"const false",(false,false))] {entry := 68,stop := [74]} [68,69]
  sequences "RELRO exit" fn_place 2 (fun b => [(74,bit (b 0)),(75,bit (b 1))])
    (fun b => if exitRun (b 0) (b 1) then [true] else [])
    [(76,"::checked_align_up",true)] {entry := 74,stop := [77,95]} [74,75]
  decisions "contiguous" fn_place 2 (fun b => [(95,bit (b 0)),(97,bit (b 1))])
    (fun b => (contiguous (b 0) (b 1) false, contiguous (b 0) (b 1) true))
    [(96,"const true",(true,true)),(98,"<=",(false,true)),(99,"const false",(false,false))]
    {entry := 95,stop := [101]} [95,97]
  sequences "RELRO extension" fn_place 3 (fun b => [(130,bit (b 0)),(132,bit (b 1)),(134,bit (b 2))])
    (fun b => if extend (b 0) (b 1) (b 2) then [true] else [])
    [(135,"::get_or_insert",true)] {entry := 130,stop := [137]} [130,132,134]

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
  rejectChanges data_fn_place fileOffsets [(121,"_154",
    .call "core::cmp::impls::{impl core::cmp::Ord for u64}::min" [.move "_155" .u64,.move "_163" .u64])]
  rejectChanges data_fn_physical packing [
    (24,"_34",.binary (.mul .panic) (.copy "_33" .u64) (.int .u64 1))]

end PlaceFlow

def main : IO Unit := do
  PlaceFlow.input
  PlaceFlow.relro
  PlaceFlow.headers
  IO.println "Checked placement, RELRO, segment and image decisions and 28 reversed branches."
