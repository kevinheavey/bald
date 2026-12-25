import BooleanChanges
import Decision
import Operands
import RestartGates
import Control_bald_resolve_lazy_table
import Control_bald_resolve_lazy_buffers
import Control_bald_resolve_group_libraries

/-! The controller must forget the previous attempt and start with fresh
eager inputs on each retry. Check the report prefix, both atomic cells,
the order selected by the owner and the conflict publication paths. -/
open Aeneas.Control.Data Observe
open Control_bald_resolve_extract Control_bald_resolve_extract_chosen
open Control_bald_resolve_extract_worklist
open Control_bald_resolve_lazy_table (data_fn_resetTable)
open Control_bald_resolve_lazy_buffers Control_bald_resolve_group_libraries
namespace RestartPaths
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private def clear (cell ordering : String) (n : Int) : Rhs :=
  .call "core::sync::atomic::{core::sync::atomic::Atomic<u8, core::sync::atomic::private::Align1<u8>>}::store"
    [.move cell .other,.int .u8 n,.move ordering .other]

def stores (t : Table) := writes t [
  (0,"_5",.other "&(*_3).regular"),(0,"_4",clear "_5" "_6" 0),
  (1,"_8",.other "&(*_3).shared"),(1,"_7",clear "_8" "_9" 0)]

def forget (t : Table) := writes t [
  (0,"_5",.call "bald_resolve_lazy_table::{bald_resolve_lazy_table::LazyTable}::reset_states"
    [.move "_6" .other,.move "_7" .other]),
  (2,"_11",.use (.copy "_4" .usize)),
  (2,"_9",.call "alloc::vec::{alloc::vec::Vec<T>}::truncate" [.move "_10" .other,.move "_11" .usize])]

def pass (t : Table) := writes t [
  (136,"_321",.use (.copy "_294" .bool)),(137,"_323",.use (.copy "_92" .u32)),
  (137,"_322",.construct "core::option::Option<u32>" (some 1) [.move "_323" .u32]),
  (138,"(*_324)",.use (.move "_322" .other)),(138,"_23",.use (.bool true))]

def owner (t : Table) := writes t [
  (366,"_793",.call "bald_resolve_extract_worklist::initial_choice" [.move "_799" .bool,.move "_800" .bool]),
  (387,"_793.12",.binary .or (.copy "_793.12" .bool) (.move "_820" .bool)),
  (401,"_853",.construct "bald_resolve_extract_chosen::DrainOrder" (some 2) []),
  (402,"_852.20",.use (.move "_853" .other)),
  (548,"_1021",.binary .eq (.move "_1022" .usize) (.int .usize 0)),
  (553,"_1027",.use (.copy "_793.10" .bool))]

def observePick (t : Table) := writes t [
  (2,"_8",.use (.copy "(*_3).after_provider" .bool)),
  (7,"(*_13)",.use (.bool true)),(9,"(*_1).last_lld_load",.use (.move "_15" .other)),
  (9,"_17",.use (.copy "(*_3).upgrade_common" .bool)),(15,"(*_24)",.use (.bool true)),
  (26,"_37",.binary .ne (.move "_38" .usize) (.move "_39" .usize)),(33,"(*_46)",.use (.bool true))]

/-- References released late draw their members in out of order. The
fields are missed_late and released_late. -/
def outOfOrder (t : Table) := writes t [
  (0,"_5",.use (.copy "(*_3).9" .bool)),(1,"_0",.use (.bool true)),
  (2,"_6",.use (.copy "(*_3).8" .bool)),(3,"_10",.other "&(*_4).order"),
  (5,"_0",.not (.move "_7" .bool)),(7,"_0",.use (.bool false))]

theorem effects :
    stores data_fn_store && forget data_fn_forget && pass data_fn_update &&
    owner data_fn_select && outOfOrder data_fn_selectLiveInputs29Ref && observePick data_fn_pick &&
    writes data_fn_back [(0,"_0",.binary .lt (.move "_4" .usize) (.move "_5" .usize))] &&
    writes data_fn_resetTable [(0,"_3",.call "bald_resolve_lazy_buffers::{bald_resolve_lazy_buffers::Slots<T>}::reset_states"
      [.move "_4" .other,.move "_5" .other])] &&
    writes data_fn_initial [(11,"_3.20",.use (.move "_6" .other)),(15,"_3.12",.use (.move "_9" .bool))] := by
  decide +kernel

open RestartGates in
def gates : IO Unit := do
  reverseBranches bool_fn_select direct [317,320,321,323,327,330,331,333,336]
  reverseBranches bool_fn_select compact [295,298,300]
  reverseBranches bool_fn_select small [355,358,361,362]
  reverseBranches bool_fn_initial depth [1]
  reverseBranches bool_fn_initial permission [12]
  reverseBranches bool_fn_early early [0,2]
  reverseBranches bool_fn_select lldReplay [394,396]
  reverseBranches bool_fn_select gnuReplay [454,456,459,463]
  reverseBranches bool_fn_pick reverseLoad [2,4]
  reverseBranches bool_fn_pick provider [26,30]
  reverseBranches bool_fn_drain finish [252,254]

def report : IO Unit := do
  check "reset before truncation" fn_forget [[0],[0,1]]
    [(0,"::reset_states",0),(2,"::truncate",1)]
  require fn_reset [(0,"::iter"),(1,"::for_each")]
  rejectChanges data_fn_forget forget [(2,"_9",.call "alloc::vec::Vec::clear" [.move "_10" .other])]
  rejectChanges data_fn_store stores [(0,"_4",clear "_5" "_6" 1),(1,"_7",clear "_8" "_9" 1)]
  rejectChanges data_fn_update pass [(137,"_322",.construct "core::option::Option<u32>" (some 0) [])]
  sequences "kept group" fn_update 1 (fun b => [(136,bit (b 0))]) (fun b => if b 0 then [true] else [])
    [(137,"::Some",true)] {entry := 136,stop := [143]} [136]
  sequences "group already seen" fn_update 3
    (fun b => [(61,bit (b 0)),(64,bit (b 1)),(67,bit (b 2))])
    (fun b => if !b 0 && b 1 && !b 2 then [1] else [])
    [(70,"::group_pass",1)] {entry := 61,stop := [56,71]} [61,64,67]

def watch : IO Unit := do
  require fn_pick [(0,"::lld_watch"),(3,"::is_some_and"),(6,".lld_conflict"),
    (12,"::contains"),(14,".lld_conflict"),(17,"::multi"),(20,"::dup"),
    (25,"::or_insert"),(28,"::definition_state"),(32,".lld_conflict")]
  sequences "publish conflict" fn_noteDefs 2 (fun b => [(1,bit (b 0)),(6,bit (b 1))])
    (fun b => if !b 0 && b 1 then [1] else []) [(7,"const true",1)] {} [1,6]
  sequences "watched provider" fn_pick 5
    (fun b => [(1,bit (b 0)),(2,"false"),(4,"false"),(9,bit (b 1)),(13,bit (b 2)),
      (18,bit (b 3)),(21,bit (b 4))])
    (fun b => if b 0 then [0] ++ (if b 1 then [] else
      (if b 2 then [1] else []) ++ (if b 3 || b 4 then [2] else [])) else [])
    [(9,".last_lld_load",0),(15,"const true",1),(25,"::or_insert",2)]
    {stop := [26]} [1,9,13,18,21]

private def call? (t : Table) (pc : Nat) (callee : String) : Option (String × List Arg) := do
  let row ← t.row? pc
  let [item] := row.filterMap (fun w => match w.value with
    | .call f args => if callee == f then some (w.place,args) else none
    | _ => none) | none
  return item

/-- Each triple gives the reset, order selection and extract blocks. -/
def retries := [(398,400,422),(467,468,474),(498,499,506),(588,589,595),
  (607,608,615),(709,710,716),(779,799,805),(916,917,924)]

def fresh (t : Table) := retries.all fun (reset,_,drain) => Id.run do
  let some (_, [_,_,_,.move count .usize]) :=
    call? t reset "bald_resolve_extract_chosen::forget_attempt" | return false
  let some (eager,[_]) := call? t (drain-2) "bald_resolve_extract_types::eager_inputs" | return false
  let some (_,[_,_,_,arg,_,_]) := call? t drain "bald_resolve_extract::engine::extract" | return false
  return arg == .move eager .other && at? t reset count == some (.use (.copy "_718" .usize))

def replay : IO Unit := do
  require fn_select [(386,"::lld_watch"),(389,"::engine::extract"),(492,"::requires_replay"),
    (504,"demand_live: move _972"),(543,"::update"),(560,"::selection_stands"),
    (613,"demand_live: move _1134"),(800,"demand_live: move _1392"),(922,"demand_live: move _1495")]
  check "GNU order" fn_selectLiveInputs25Ref [[1]]
    [(5,"::in_scan_order_seeded",1),(29,"::in_scan_order_seeded",1)]
  for (reset,order,drain) in retries do
    let mode := if order == 400 then "::LldDepthFirst" else "::{closure#25}"
    check s!"retry at bb{reset}" fn_select [[0,1,2,3]]
      [(reset,"::forget_attempt",0),(order,mode,1),(drain-2,"::eager_inputs",2),(drain,"::engine::extract",3)]
      [] {entry := reset,stop := [drain+1]}
  decisions "out of order" fn_selectLiveInputs29Ref 2 (fun b => [(0,bit (b 0)),(2,bit (b 1))])
    (fun b => if b 0 then "missed" else if b 1 then "unsorted" else "kept")
    [(1,"const true","missed"),(5,"~(move _7)","unsorted"),(7,"const false","kept")] {} [0,2]
  rejectChanges data_fn_selectLiveInputs29Ref outOfOrder [(0,"_5",.use (.copy "(*_3).8" .bool)),
    (2,"_6",.use (.copy "(*_3).9" .bool)),(5,"_0",.use (.move "_7" .bool))]
  sequences "held replay" fn_select 3
    (fun b => [(483,bit (b 0)),(485,bit (b 1)),(493,bit (b 2))])
    (fun b => if !b 0 && (b 1 || b 2) then [1] else []) [(499,"::forget_attempt",1)]
    {entry := 483,stop := [500,537,539]} [483,485,493]
  sequences "group retry" fn_select 5
    (fun b => [(544,bit (b 0)),(548,bit (b 1)),(551,bit (b 2)),(553,bit (b 3)),(561,bit (b 4))])
    (fun b => if b 0 && !(b 1 && (b 2 || !b 3) && b 4) then [1] else []) [(589,"::forget_attempt",1)]
    {entry := 544,stop := [562,590,673]} [544,548,551,553,561]
  -- A group retry can itself draw members in out of order.
  sequences "group retry out of order" fn_select 1 (fun b => [(604,bit (b 0))])
    (fun b => if b 0 then [1] else []) [(608,"::forget_attempt",1)]
    {entry := 603,stop := [609,647]} [604]
  rejectChanges data_fn_select owner [(387,"_793.12",.use (.copy "_793.12" .bool)),
    (553,"_1027",.use (.copy "_793.8" .bool))]
  rejectChanges data_fn_select fresh [(399,"_843",.other "omitted reset"),
    (399,"_851",.use (.int .usize 0)),(421,"_874",.use (.copy "_live" .other))]

end RestartPaths

def main : IO Unit := do
  RestartPaths.gates
  RestartPaths.report
  RestartPaths.watch
  RestartPaths.replay
  IO.println "Checked eleven restart decisions, eight retries, paired atomic resets and report truncation."
