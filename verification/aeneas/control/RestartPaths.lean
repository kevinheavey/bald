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
  (134,"_317",.use (.copy "_293" .bool)),(135,"_319",.use (.copy "_91" .u32)),
  (135,"_318",.construct "core::option::Option<u32>" (some 1) [.move "_319" .u32]),
  (136,"(*_320)",.use (.move "_318" .other)),(136,"_23",.use (.bool true))]

def owner (t : Table) := writes t [
  (349,"_765",.call "bald_resolve_extract_worklist::initial_choice" [.move "_771" .bool,.move "_772" .bool]),
  (370,"_765.6",.binary .or (.copy "_765.6" .bool) (.move "_792" .bool)),
  (384,"_825",.construct "bald_resolve_extract_chosen::DrainOrder" (some 2) []),
  (385,"_824.14",.use (.move "_825" .other)),
  (527,"_985",.binary .eq (.move "_986" .usize) (.int .usize 0))]

def observePick (t : Table) := writes t [
  (2,"_8",.use (.copy "(*_3).after_provider" .bool)),
  (7,"(*_13)",.use (.bool true)),(9,"(*_1).last_lld_load",.use (.move "_15" .other)),
  (9,"_17",.use (.copy "(*_3).upgrade_common" .bool)),(15,"(*_24)",.use (.bool true)),
  (26,"_37",.binary .ne (.move "_38" .usize) (.move "_39" .usize)),(33,"(*_46)",.use (.bool true))]

theorem effects :
    stores data_fn_store && forget data_fn_forget && pass data_fn_update &&
    owner data_fn_select && observePick data_fn_pick &&
    writes data_fn_back [(0,"_0",.binary .lt (.move "_4" .usize) (.move "_5" .usize))] &&
    writes data_fn_resetTable [(0,"_3",.call "bald_resolve_lazy_buffers::{bald_resolve_lazy_buffers::Slots<T>}::reset_states"
      [.move "_4" .other,.move "_5" .other])] &&
    writes data_fn_initial [(11,"_3.14",.use (.move "_6" .other)),(15,"_3.6",.use (.move "_9" .bool))] := by
  decide +kernel

open RestartGates in
def gates : IO Unit := do
  reverseBranches bool_fn_select direct [305,308,309,311,313,314,316,319]
  reverseBranches bool_fn_select compact [283,286,288]
  reverseBranches bool_fn_select small [338,341,344,345]
  reverseBranches bool_fn_initial depth [1]
  reverseBranches bool_fn_initial permission [12]
  reverseBranches bool_fn_early early [0,2]
  reverseBranches bool_fn_select lldReplay [377,379]
  reverseBranches bool_fn_select gnuReplay [437,439,442,446]
  reverseBranches bool_fn_pick reverseLoad [2,4]
  reverseBranches bool_fn_pick provider [26,30]
  reverseBranches bool_fn_drain finish [231,233]

def report : IO Unit := do
  check "reset before truncation" fn_forget [[0],[0,1]]
    [(0,"::reset_states",0),(2,"::truncate",1)]
  require fn_reset [(0,"::iter"),(1,"::for_each")]
  rejectChanges data_fn_forget forget [(2,"_9",.call "alloc::vec::Vec::clear" [.move "_10" .other])]
  rejectChanges data_fn_store stores [(0,"_4",clear "_5" "_6" 1),(1,"_7",clear "_8" "_9" 1)]
  rejectChanges data_fn_update pass [(135,"_318",.construct "core::option::Option<u32>" (some 0) [])]
  sequences "kept group" fn_update 1 (fun b => [(134,bit (b 0))]) (fun b => if b 0 then [true] else [])
    [(135,"::Some",true)] {entry := 134,stop := [141]} [134]
  sequences "group already seen" fn_update 3
    (fun b => [(59,bit (b 0)),(62,bit (b 1)),(65,bit (b 2))])
    (fun b => if !b 0 && b 1 && !b 2 then [1] else [])
    [(68,"::group_pass",1)] {entry := 59,stop := [54,69]} [59,62,65]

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
def retries := [(382,384,406),(451,452,458),(478,479,486),(543,544,550),
  (617,618,624),(678,694,700),(790,791,798)]

def fresh (t : Table) := retries.all fun (reset,_,drain) => Id.run do
  let some (_, [_,_,_,.move count .usize]) :=
    call? t reset "bald_resolve_extract_chosen::forget_attempt" | return false
  let some (eager,[_]) := call? t (drain-2) "bald_resolve_extract_types::eager_inputs" | return false
  let some (_,[_,_,_,arg,_,_]) := call? t drain "bald_resolve_extract::engine::extract" | return false
  return arg == .move eager .other && at? t reset count == some (.use (.copy "_706" .usize))

def replay : IO Unit := do
  require fn_select [(369,"::lld_watch"),(372,"::engine::extract"),(472,"::requires_replay"),
    (483,"demand_live: move _936"),(522,"::update"),(534,"::selection_stands"),
    (694,"demand_live: move _1241"),(795,"demand_live: move _1335")]
  check "GNU order" fn_selectLiveInputs23Ref [[1]]
    [(4,"::in_scan_order_seeded",1),(28,"::in_scan_order_seeded",1)]
  for (reset,order,drain) in retries do
    let mode := if order == 384 then "::LldDepthFirst" else "::{closure#23}"
    check s!"retry at bb{reset}" fn_select [[0,1,2,3]]
      [(reset,"::forget_attempt",0),(order,mode,1),(drain-2,"::eager_inputs",2),(drain,"::engine::extract",3)]
      [] {entry := reset,stop := [drain+1]}
  sequences "held replay" fn_select 2 (fun b => [(466,bit (b 0)),(473,bit (b 1))])
    (fun b => if !b 0 && b 1 then [1] else []) [(478,"::forget_attempt",1)]
    {entry := 466,stop := [479,516,518]} [466,473]
  sequences "group retry" fn_select 3
    (fun b => [(523,bit (b 0)),(527,bit (b 1)),(535,bit (b 2))])
    (fun b => if b 0 && !(b 1 && b 2) then [1] else []) [(543,"::forget_attempt",1)]
    {entry := 523,stop := [536,544,582]} [523,527,535]
  rejectChanges data_fn_select owner [(370,"_765.6",.use (.copy "_765.6" .bool))]
  rejectChanges data_fn_select fresh [(382,"_815",.other "omitted reset"),
    (382,"_823",.use (.int .usize 0)),(404,"_846",.use (.copy "_live" .other))]

end RestartPaths

def main : IO Unit := do
  RestartPaths.gates
  RestartPaths.report
  RestartPaths.watch
  RestartPaths.replay
  IO.println "Checked eleven restart decisions, seven retries, paired atomic resets and report truncation."
