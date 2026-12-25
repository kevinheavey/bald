import Decision
import Scalar
import DynArchiveQueueMir
import Control_bald_resolve_lazy_table
import Control_bald_resolve_extract_queue
import Control_bald_resolve_extract_worklist
import Control_bald_resolve_extract_chosen
import Control_bald_resolve_extract_speculate

/-! Definition visibility, conditional seeds and arbitration on the worker queue.
The bits below are values of the named predicates, including lookup results.
A repeated predicate always gets the same input. -/
open Observe Aeneas.Control.Data Relr.Dynamic.Archive.Queue
open Control_bald_resolve_extract_queue Control_bald_resolve_extract_worklist
open Control_bald_resolve_extract_chosen Control_bald_resolve_extract_speculate

open Control_bald_resolve_lazy_table (fn_needs fn_maxTest data_fn_needs)

namespace ArchiveQueue
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem joins :
    writes data_fn_needs [(0,"_3",.use (.copy "_2" .bool)),(4,"_0",.not (.move "_6" .bool))] &&
    writes data_fn_keeps [
      (2,"_0",.call "bald_resolve_lazy_table::{bald_resolve_lazy_table::Definition}::needs_provider"
        [.move "_4" .other,.bool false]),
      (5,"_10",.use (.copy "(*_2).upgrade_common" .bool)),
      (5,"_0",.call "bald_resolve_lazy_table::{bald_resolve_lazy_table::Definition}::needs_provider"
        [.move "_7" .other,.move "_10" .bool])] &&
    writes data_fn_seed [(32,"_44",.not (.move "_49" .bool)),(36,"_44",.use (.bool false)),
      (37,"_16",.not (.move "_44" .bool)),(40,"_16",.use (.bool false)),
      (41,"_56",.use (.copy "_16" .bool))] &&
    writes data_fn_admits [
      (18,"_34",.binary .eq (.move "_35" .usize) (.move "_36" .usize)),
      (23,"_39",.not (.move "_43" .bool)),(24,"_39",.use (.bool false)),
      (27,"_54",.use (.copy "_39" .bool)),(29,"_0",.use (.copy "_39" .bool))] &&
    writes data_fn_tentative [(4,"_8",.not (.move "_12" .bool))] := by
  decide +kernel

def retain (t : Table) (definer position : Nat) : Option Bool := do
  let e ← Math.run t [("(*_3)",definer),("(*_1._0)",position)] [(0,["_4","_5","_6"])]
  let some (.binary .gt x y) := at? t 0 "_0" | none
  let some (.usize,a) := argValue e x | none
  let some (.usize,b) := argValue e y | none
  return decide (a > b)

theorem earlier (i j : Nat) : retain data_fn_earlier i j = some (Mir.retain i j) := by rfl

def visible : IO Unit := do
  require fn_merge [(0,".local"),(1,".upgrade_common"),(3,"::is_lld")]
  decisions "definition state" fn_merge 3
    (fun b => [(0,bit (b 0)),(1,bit (b 1)),(4,bit (b 2))])
    (fun b => Mir.merge (b 0) (b 1) (b 2) 0 1)
    [(6,"::regular_state",0),(9,"::definition_state",1)] {} [0,1,4]
  require fn_settled [(0,"::definition_state"),(1,".blocked"),(3,"::default_blocked"),
    (7,".after_provider"),(8,".expression")]
  for defined in [false,true] do
    decisions "queue settled" fn_settled 4
      (fun b => [(1,bit (b 0)),(4,bit (b 1)),(7,bit (b 2)),(8,bit (b 3))])
      (fun b => Mir.settled (b 0) (b 1) (b 2) (b 3) defined)
      [(6,"const true",true),(9,"::is_defined",defined),(11,"const false",false)]
      {} (if defined then [1,4,7,8] else [1,4])
  require fn_maxTest [(0,"::Real")]
  require fn_needs [(1,"::{promoted_const}"),(3,"::is_defined")]
  require fn_keeps [(0,".local"),(1,"_4 ←"),(1,"::regular_state"),(4,"_7 ←"),(4,"::definition_state")]
  for s in [:4] do
    decisions "need a provider" fn_needs 1 (fun b => [(0,bit (b 0))])
      (fun b => Mir.keeps false (b 0) 0 s)
      [(1,"::ne",s != 3),(4,"~(",s == 0)] {} (if s == 1 then [0] else [])
    for r in [:4] do
      for upgrade in [false,true] do
        decisions "keep seed" fn_keeps 1 (fun b => [(0,bit (b 0))])
          (fun b => Mir.keeps (b 0) upgrade r s)
          [(2,"::needs_provider",r == 0),(5,"::needs_provider",if upgrade then s != 3 else s == 0)]
          {} (if r == 0 && s == 3 then [0] else [])

def seeds : IO Unit := do
  require fn_common [(0,"::Common")]
  require fn_seed [(9,".expression"),(10,"::keeps_seed"),(13,".local"),(14,"::regular_state"),
    (15,"::eq"),(19,"::reopened"),(22,"::hides"),(26,".expression"),(27,"::is_lld"),
    (30,"::conditional_for"),(31,"::is_empty"),(42,"::push")]
  for conditional in [false,true] do
    decisions "seed filter" fn_seed 9
      (fun b => [(8,bit (b 0)),(9,bit (b 1)),(11,bit (b 2)),(13,bit (b 3)),
        (16,bit (b 4)),(20,bit (b 5)),(23,bit (b 6)),(25,bit (b 7)),(26,bit (b 1)),(28,bit (b 8))])
      (fun b => Mir.seed (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) conditional)
      [(40,"const false",false),(36,"const false",true),(32,"~(",!conditional)]
      {entry := 8,stop := [41]}
      ([8,9,11,13,16,20,23] ++ if conditional then [25,26,28] else [])
  sequences "push seed" fn_seed 1 (fun b => [(41,bit (b 0))])
    (fun b => if b 0 then [true] else []) [(42,"::push",true)]
    {entry := 41,stop := [5,42]} [41]

def claims : IO Unit := do
  require fn_prior [(2,"::is_some_and"),(5,"::is_lld")]
  for shared in [false,true] do
    decisions "prior strong" fn_prior 2
      (fun b => [(3,bit (b 0)),(6,bit (b 1))]) (fun b => Mir.prior (b 0) (b 1) shared)
      [(4,"const true",true),(7,"const false",false),(9,"::before",shared)]
      {} (if shared then [3,6] else [3])
  require fn_scan [(0,".upgrade_common"),(1,"::multi"),(3,"::first_member")]
  for first in [false,true] do
    decisions "scan pick" fn_scan 2
      (fun b => [(0,bit (b 0)),(2,bit (b 1))]) (fun b => Mir.scan (b 0) (b 1) first)
      [(5," != ",!first),(7,"const false",false)] {} (if first then [] else [0,2])
  require fn_policy [(0,"::Lld")]
  require fn_admits [(12,".upgrade_common"),(13,"::multi"),(17,"::or_insert"),(20,"::eq"),(22,"::scan_pick")]
  for scan in [false,true] do
    decisions "admit member" fn_admits 4
      (fun b => [(12,bit (b 0)),(14,bit (b 1)),(18,bit (b 2)),(21,bit (b 3))])
      (fun b => Mir.admits (b 0) (b 1) (b 2) (b 3) scan)
      [(32,"const true",true),(19,"const true",true),(23,"~(",!scan),(24,"const false",false)]
      {entry := 12,stop := [25,33]} (if scan then [12,14,18] else [12,14,18,21])
  require fn_tentative [(1,"::settled"),(5,"::then_some")]
  for live in [false,true] do
    decisions "tentative claim" fn_tentative 1 (fun b => [(2,bit (b 0))])
      (fun b => Mir.tentative (b 0) live) [(3,"const false",false),(4,"~(",!live)]
      {} (if live then [] else [2])
  require fn_segment [(21,"::admits")]
  decisions "claim segment" fn_segment 2
    (fun b => [(19,bit (b 0)),(22,bit (b 1))]) (fun b => Mir.claim (b 0) (b 1))
    [(23,"::dup",true),(6,"::next",false)] {entry := 19,stop := [6,23]} [19,22]
  rejectChanges data_fn_earlier (fun t => retain t 1 1 == some false) [
    (0,"_0",.binary .ge (.move "_5" .usize) (.move "_6" .usize))]

end ArchiveQueue

def main : IO Unit := do
  ArchiveQueue.visible
  ArchiveQueue.seeds
  ArchiveQueue.claims
  IO.println "Checked archive seed visibility, worker filters, prior definitions and claims."
