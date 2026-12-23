import Decision
import BooleanChanges
import HeaderFloor
import Operands
import Control_bald_layout_script_pass
import Control_bald_layout_script_phdr_members
import Control_bald_script_operators
import DynPlaceScriptMir

/-! The script pass asks whether the new snapshot is stable and whether
the reserves cover the LOADs and the other headers. A two-cycle in either
count forces a floor in its own Reserve. End each region at the next phase of
the Rust loop. Read all comparisons and the two maxima at their own sites. The plan uses the reserved
header count as a cap in the absence of an explicit PHDRS list. -/
open Aeneas.Control.Data Observe Control_bald_layout_script_pass Control_bald_script_operators
open Control_bald_layout_script_phdr_members
open Relr.Dynamic.Place.Script

namespace ScriptPass

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def maximum (a b : String) := Rhs.call "core::cmp::impls::{impl core::cmp::Ord for u64}::max"
  [.move a .u64,.move b .u64]

def reserve (method : String) (args : List Arg) := Rhs.call
  ("bald_layout_script_phdr_members::reserve::{bald_layout_script_phdr_members::reserve::Reserve}::" ++ method)
  args

/-- _125 and _126 are the reserves of the LOADs and of the other headers.
A pass offers each its own request (_107, _95) and count (_307, _339),
and a retry requests what that reserve returns. The comparison with the last
snapshot gets this pass's counters and the number of the round. -/
def tests (t : Table) := writes t [
  (44,"_136",.construct "core::ops::range::Range<i32>" none [.int .i32 0,.int .i32 Mir.passes]),
  (172,"_384",.binary .eq (.move "_385" .u64) (.move "_386" .u64)),
  (177,"_394",.other "&_126"),
  (177,"_395",.use (.copy "_95" .u64)),
  (177,"_396",.use (.copy "_339" .u64)),
  (177,"_393",reserve "covers" [.move "_394" .other,.move "_395" .u64,.move "_396" .u64]),
  (180,"_405",.other "&_223.replayed.counters"),
  (180,"_407",.other "&_141"),
  (185,"_410",.other "&_125"),
  (185,"_411",.use (.copy "_107" .u64)),
  (185,"_413",.use (.copy "_307" .usize)),
  (185,"_412",.cast .u64 (.move "_413" .usize)),
  (185,"_382",reserve "covers" [.move "_410" .other,.move "_411" .u64,.move "_412" .u64]),
  (84,"_198",.use (.copy "_164" .u64)),
  (85,"_201",.binary (.mul .panic) (.copy "_198" .u64) (.copy "_199" .u64)),
  (85,"_197",.use (.move "_201" .u64)),
  (85,"_202",.binary (.add .panic) (.copy "_195" .u64) (.copy "_197" .u64)),
  (85,"_194",.use (.move "_202" .u64)),
  (373,"_617",.use (.copy "_158" .u64)),
  (373,"_618",.use (.copy "_164" .u64)),
  (373,"_616",.call "core::cmp::impls::{impl core::cmp::Ord for u64}::min"
    [.move "_617" .u64,.move "_618" .u64]),
  (374,"_613",.call "core::option::{core::option::Option<T>}::map_or"
    [.move "_614" .other,.move "_616" .u64,.move "_619" .other]),
  (375,"_620",.use (.copy "_194" .u64)),
  (375,"_611",.construct "bald_layout_script_order::Plan" none [
    .move "_612" .other,.move "_613" .u64,.move "_620" .u64,.move "_621" .u64,.move "_622" .u64,
    .move "_623" .other,.move "_624" .other,.move "_625" .other,.move "_626" .other,
    .move "_627" .other,.move "_628" .other,.move "_629" .other,.move "_630" .other]),
  (468,"_640",.other "&two-phase-mut _126"),
  (468,"_641",.use (.copy "_95" .u64)),
  (468,"_642",.use (.copy "_339" .u64)),
  (468,"_639",reserve "next" [.move "_640" .other,.move "_641" .u64,.move "_642" .u64]),
  (469,"_95",.use (.move "_639" .u64)),
  (469,"_644",.other "&two-phase-mut _125"),
  (469,"_645",.use (.copy "_107" .u64)),
  (469,"_647",.use (.copy "_307" .usize)),
  (469,"_646",.cast .u64 (.move "_647" .usize)),
  (469,"_643",reserve "next" [.move "_644" .other,.move "_645" .u64,.move "_646" .u64]),
  (470,"_107",.use (.move "_643" .u64))]

def covers (t : Table) := writes t [
  (0,"_5",.use (.copy "_3" .u64)),(0,"_6",.use (.copy "_2" .u64)),
  (0,"_4",.binary .eq (.move "_5" .u64) (.move "_6" .u64)),
  (2,"_8",.use (.copy "(*_1).floor" .u64)),
  (2,"_7",.binary .ne (.move "_8" .u64) (.int .u64 0)),
  (3,"_9",.use (.copy "_3" .u64)),(3,"_10",.use (.copy "_2" .u64)),
  (3,"_0",.binary .le (.move "_9" .u64) (.move "_10" .u64))]

def next (t : Table) := writes t [
  (0,"_5",.other "&(*_1).requested"),(0,"_8",.use (.copy "_3" .u64)),
  (0,"_7",.construct "core::option::Option<u64>" (some 1) [.move "_8" .u64]),
  (0,"_6",.other "&_7"),
  (0,"_4",.call "core::option::{impl core::cmp::PartialEq<core::option::Option<T>> for core::option::Option<T>}::eq"
    [.move "_5" .other,.move "_6" .other]),
  (2,"_10",.use (.copy "_3" .u64)),(2,"_11",.use (.copy "_2" .u64)),
  (2,"_9",.binary .ne (.move "_10" .u64) (.move "_11" .u64)),
  (3,"_14",.use (.copy "(*_1).floor" .u64)),(3,"_15",.use (.copy "_2" .u64)),
  (3,"_13",maximum "_14" "_15"),
  (4,"_16",.use (.copy "_3" .u64)),(4,"_12",maximum "_13" "_16"),
  (5,"(*_1).floor",.use (.move "_12" .u64)),
  (8,"_18",.use (.copy "_2" .u64)),
  (8,"_17",.construct "core::option::Option<u64>" (some 1) [.move "_18" .u64]),
  (8,"(*_1).requested",.use (.move "_17" .other)),
  (8,"_19",.use (.copy "_3" .u64)),(8,"_20",.use (.copy "(*_1).floor" .u64)),
  (8,"_0",maximum "_19" "_20")]

theorem comparisons : tests data_fn_assign ∧ covers data_fn_covers ∧ next data_fn_next := by
  decide +kernel

/-- Evaluate the default passed to Option.map_or when PHDRS is absent. -/
def headerCount (t : Table) (requested reserved : Nat) : Option Nat := do
  let some (.use x) := at? t 373 "_617" | none
  let some (.use y) := at? t 373 "_618" | none
  let env := [("_158",requested),("_164",reserved)]
  let some (.u64,n) := argValue env x | none
  let some (.u64,m) := argValue env y | none
  let some (.call "core::cmp::impls::{impl core::cmp::Ord for u64}::min" [a,b]) :=
    at? t 373 "_616" | none
  let args := [("_617",n),("_618",m)]
  let some (.u64,left) := argValue args a | none
  let some (.u64,right) := argValue args b | none
  let some (.call "core::option::{core::option::Option<T>}::map_or" [_,defaultCount,_]) :=
    at? t 374 "_613" | none
  let some (.u64,count) := argValue [("_616",min left right)] defaultCount | none
  return count

theorem fitsTable (requested reserved : Nat) :
    headerCount data_fn_assign requested reserved = some (min requested reserved) ∧
    min requested reserved ≤ reserved := by
  exact ⟨rfl, Nat.min_le_right _ _⟩

/-- On a restart Rust replaces the previous snapshot unconditionally.
Only GNU scripts with MEMORY regions carry allocation status from
the old map into the new one. The contents of the maps are inputs. -/
def snapshot (t : Table) := writes t [
  (0,"_20",.use (.copy "_1.lld" .bool)),
  (470,"_651",.other "&mut _115"),
  (470,"_650",.other "&two-phase-mut (*_651)"),
  (470,"_653",.other "&(*_2) with_metadata(read _2.metadata)"),
  (470,"_652",.call "bald_layout_script_empty::snapshots" [.move "_653" .other]),
  (471,"_649",.call "core::mem::replace" [.move "_650" .other,.move "_652" .other]),
  (472,"_654",.use (.copy "_20" .bool)),
  (473,"_658",.other "&(*_9)"),
  (473,"_657",.call "bald_script_sections::{bald_script_sections::Sections}::regions"
    [.move "_658" .other]),
  (474,"_656",.other "&(*_657) with_metadata(read _657.metadata)"),
  (474,"_655",.call "core::slice::{[T]}::is_empty" [.move "_656" .other]),
  (477,"_661",.other "&mut _115"),
  (477,"_660",.other "&two-phase-mut (*_661)"),
  (477,"_663",.other "&_649"),
  (477,"_662",.other "&(*_663)"),
  (477,"_659",.call "bald_layout_script_empty::keep_allocated"
    [.move "_660" .other,.move "_662" .other])]

theorem snapshot_args : snapshot data_fn_assign ∧
    bool_fn_assign.edge? 472 = some (.branch (.move "_654" .bool) 479 473) ∧
    bool_fn_assign.edge? 475 = some (.branch (.move "_655" .bool) 476 477) := by decide +kernel

def allocation : IO Unit := do
  sequences "script MEMORY snapshot" fn_assign 2 (fun b => [(472,bit (b 0)),(475,bit (b 1))])
    (fun b => ["snapshot","replace"] ++
      if b 0 then [] else ["regions","empty"] ++ if b 1 then [] else ["keep"])
    [(470,"::snapshots","snapshot"),(471,"::replace","replace"),(473,"::regions","regions"),
     (474,"::is_empty","empty"),(477,"::keep_allocated","keep")]
    {entry := 470, stop := [479]} [472,475]
  rejectChanges data_fn_assign snapshot [
    (471,"_649",.call "core::mem::replace" [.move "_650" .other,.move "_649" .other]),
    (472,"_654",.use (.bool false)),
    (474,"_655",.use (.bool true)),
    (477,"_663",.other "&_115"),
    (477,"_659",.call "bald_layout_script_empty::keep_allocated"
      [.move "_662" .other,.move "_660" .other])]

def restarts : IO Unit := do
  require fn_assign [(173,"::eq"),(175,"::eq"),(180,"::is_some_and"),(182,"::is_some")]
  reverseBranches bool_fn_assign HeaderFloor.deficit [164,166]
  reverseBranches bool_fn_assign HeaderFloor.update [465]
  rejectChanges data_fn_assign HeaderFloor.operands [
    (82,"_164",HeaderFloor.minimum "_165" "_193"),
    (167,"_379",maximum "_380" "_381"),
    (168,"_374",.binary .le (.move "_378" .u64) (.move "_379" .u64)),
    (171,"_383",.use (.bool false)),
    (466,"_634",maximum "_635" "_636"),
    (467,"_131",.use (.copy "_369" .u64))]
  let same := [0,2,4,6,8,10]
  decisions "script snapshot" fn_same 6
    (fun b => same.zipIdx.map fun (pc,i) => (pc,bit (b i)))
    (fun b =>
      let answer := Mir.same (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
      (answer false, answer true))
    [(11,"const true",(true,true)),(12,s!"== const {Mir.passes-1}i32",(false,true)),
     (20,"const false",(false,false))] {} same
  let gates := [171,172,174,176,178,181,183]
  decisions "settled" fn_assign 7
    (fun b => gates.zipIdx.map fun (pc,i) => (pc,bit (b i)))
    (fun b =>
      let answer := fun loads => Mir.done (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) loads
      (answer false, answer true))
    [(184,"const true",(true,true)), (185,"::covers",(false,true)),
     (193,"const false",(false,false))]
    {entry := 171,stop := [194]} gates
  decisions "reserve covers" fn_covers 2 (fun b => [(0,bit (b 0)),(2,bit (b 1))])
    (fun b => (Mir.covers (b 0) (b 1) false, Mir.covers (b 0) (b 1) true))
    [(1,"const true",(true,true)),(3,"<=",(false,true)),(4,"const false",(false,false))] {} [0,2]
  sequences "reserve floor" fn_next 2 (fun b => [(1,bit (b 0)), (2,bit (b 1))])
    (fun b =>
      let n := if b 1 then 8 else 9
      (if Mir.bump 3 n 9 (if b 0 then some 9 else none) == 3 then []
        else ["floor","actual","store"]) ++ ["request","reserve"])
    [(3,"::max","floor"),(4,"::max","actual"),(5,"(*_1).floor = move _12","store"),
     (8,"(*_1).requested = move _17","request"),(8,"::max","reserve")]
    {} [1,2]
  rejectChanges data_fn_assign tests [
    (44,"_136",.construct "core::ops::range::Range<i32>" none [.int .i32 0,.int .i32 7]),
    (177,"_394",.other "&_125"),
    (180,"_407",.other "&_123"),
    (185,"_411",.use (.copy "_95" .u64)),
    (468,"_642",.use (.copy "_95" .u64)),
    (469,"_644",.other "&two-phase-mut _126"),
    (470,"_107",.use (.copy "_107" .u64)),
    (373,"_616",maximum "_617" "_618"),
    (374,"_613",.call "core::option::{core::option::Option<T>}::map_or"
      [.move "_614" .other,.move "_617" .u64,.move "_619" .other])]
  rejectChanges data_fn_covers covers [
    (0,"_6",.use (.copy "_3" .u64)),
    (3,"_0",.binary .lt (.move "_9" .u64) (.move "_10" .u64))]
  rejectChanges data_fn_next next [
    (4,"_12",maximum "_13" "_15"),
    (8,"_18",.use (.copy "_3" .u64)),
    (8,"_20",.use (.copy "_2" .u64))]

/-- These mutations complement the all-input functional proof of eval.
They test that the same operator and driver select the same Rust arm. -/
def arithmetic : IO Unit := do
  decisions "alignment policy" fn_alignment 3
    (fun b => [(0,bit (b 0)),(1,bit (b 1)),(3,bit (b 2))])
    (fun b => Mir.legal (b 0) (if b 1 then if b 2 then 4 else 3 else 0))
    [(6,"::Err",false),(10,"::Ok",true)] {} [0,1,3]
  decisions "alignment" fn_alignN 1 (fun b => [(0,bit (b 0))])
    (fun b => Mir.align 7 (if b 0 then 1 else 4))
    [(1,"copy _1",7),(2,"::wrapping_add",8)] {} [0]
  for (tag,zeroPC,lld,u,s) in [("Div",7,9,"panic./","::wrapping_div"),
      ("Mod",13,18,"panic.%","::wrapping_rem")] do
    decisions tag fn_eval 2
      (fun b => [(0,tag),(zeroPC,bit (b 0)),(lld,bit (b 1))])
      (fun b => if b 0 then "error" else if b 1 then "unsigned" else "signed")
      [(15,"::invalid_input_cause","error"),(lld+1,u,"unsigned"),(lld+2,s,"signed")]
      {} [zeroPC,lld]
  decisions "logical and" fn_eval 1 (fun b => [(0,"AndAnd"),(29,bit (b 0))])
    (· 0) [(30,"!=",true),(31,"const false",false)] {} [29]
  decisions "logical or" fn_eval 1 (fun b => [(0,"OrOr"),(34,bit (b 0))])
    (· 0) [(35,"const true",true),(36,"!=",false)] {} [34]

end ScriptPass

def main : IO Unit := do
  ScriptPass.allocation
  ScriptPass.restarts
  ScriptPass.arithmetic
  IO.println "Checked script convergence, header capacity, both reserves, MEMORY snapshots and 32 reversed branches."
