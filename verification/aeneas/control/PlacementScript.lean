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
A pass offers each its own request (_107, _95) and count (_306, _338),
and a retry requests what that reserve returns. -/
def tests (t : Table) := writes t [
  (44,"_136",.construct "core::ops::range::Range<i32>" none [.int .i32 0,.int .i32 Mir.passes]),
  (172,"_383",.binary .eq (.move "_384" .u64) (.move "_385" .u64)),
  (177,"_393",.other "&_126"),
  (177,"_394",.use (.copy "_95" .u64)),
  (177,"_395",.use (.copy "_338" .u64)),
  (177,"_392",reserve "covers" [.move "_393" .other,.move "_394" .u64,.move "_395" .u64]),
  (185,"_407",.other "&_125"),
  (185,"_408",.use (.copy "_107" .u64)),
  (185,"_410",.use (.copy "_306" .usize)),
  (185,"_409",.cast .u64 (.move "_410" .usize)),
  (185,"_381",reserve "covers" [.move "_407" .other,.move "_408" .u64,.move "_409" .u64]),
  (84,"_197",.use (.copy "_163" .u64)),
  (85,"_200",.binary (.mul .panic) (.copy "_197" .u64) (.copy "_198" .u64)),
  (85,"_196",.use (.move "_200" .u64)),
  (85,"_201",.binary (.add .panic) (.copy "_194" .u64) (.copy "_196" .u64)),
  (85,"_193",.use (.move "_201" .u64)),
  (369,"_607",.use (.copy "_157" .u64)),
  (369,"_608",.use (.copy "_163" .u64)),
  (369,"_606",.call "core::cmp::impls::{impl core::cmp::Ord for u64}::min"
    [.move "_607" .u64,.move "_608" .u64]),
  (370,"_603",.call "core::option::{core::option::Option<T>}::map_or"
    [.move "_604" .other,.move "_606" .u64,.move "_609" .other]),
  (371,"_610",.use (.copy "_193" .u64)),
  (371,"_601",.construct "bald_layout_script_order::Plan" none [
    .move "_602" .other,.move "_603" .u64,.move "_610" .u64,.move "_611" .u64,.move "_612" .u64,
    .move "_613" .other,.move "_614" .other,.move "_615" .other,.move "_616" .other,
    .move "_617" .other,.move "_618" .other,.move "_619" .other,.move "_620" .other]),
  (451,"_630",.other "&two-phase-mut _126"),
  (451,"_631",.use (.copy "_95" .u64)),
  (451,"_632",.use (.copy "_338" .u64)),
  (451,"_629",reserve "next" [.move "_630" .other,.move "_631" .u64,.move "_632" .u64]),
  (452,"_95",.use (.move "_629" .u64)),
  (452,"_634",.other "&two-phase-mut _125"),
  (452,"_635",.use (.copy "_107" .u64)),
  (452,"_637",.use (.copy "_306" .usize)),
  (452,"_636",.cast .u64 (.move "_637" .usize)),
  (452,"_633",reserve "next" [.move "_634" .other,.move "_635" .u64,.move "_636" .u64]),
  (453,"_107",.use (.move "_633" .u64))]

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
  let some (.use x) := at? t 369 "_607" | none
  let some (.use y) := at? t 369 "_608" | none
  let env := [("_157",requested),("_163",reserved)]
  let some (.u64,n) := argValue env x | none
  let some (.u64,m) := argValue env y | none
  let some (.call "core::cmp::impls::{impl core::cmp::Ord for u64}::min" [a,b]) :=
    at? t 369 "_606" | none
  let args := [("_607",n),("_608",m)]
  let some (.u64,left) := argValue args a | none
  let some (.u64,right) := argValue args b | none
  let some (.call "core::option::{core::option::Option<T>}::map_or" [_,defaultCount,_]) :=
    at? t 370 "_603" | none
  let some (.u64,count) := argValue [("_606",min left right)] defaultCount | none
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
  (453,"_641",.other "&mut _115"),
  (453,"_640",.other "&two-phase-mut (*_641)"),
  (453,"_643",.other "&(*_2) with_metadata(read _2.metadata)"),
  (453,"_642",.call "bald_layout_script_empty::snapshots" [.move "_643" .other]),
  (454,"_639",.call "core::mem::replace" [.move "_640" .other,.move "_642" .other]),
  (455,"_644",.use (.copy "_20" .bool)),
  (456,"_648",.other "&(*_9)"),
  (456,"_647",.call "bald_script_sections::{bald_script_sections::Sections}::regions"
    [.move "_648" .other]),
  (457,"_646",.other "&(*_647) with_metadata(read _647.metadata)"),
  (457,"_645",.call "core::slice::{[T]}::is_empty" [.move "_646" .other]),
  (460,"_651",.other "&mut _115"),
  (460,"_650",.other "&two-phase-mut (*_651)"),
  (460,"_653",.other "&_639"),
  (460,"_652",.other "&(*_653)"),
  (460,"_649",.call "bald_layout_script_empty::keep_allocated"
    [.move "_650" .other,.move "_652" .other])]

theorem snapshot_args : snapshot data_fn_assign ∧
    bool_fn_assign.edge? 455 = some (.branch (.move "_644" .bool) 462 456) ∧
    bool_fn_assign.edge? 458 = some (.branch (.move "_645" .bool) 459 460) := by decide +kernel

def allocation : IO Unit := do
  sequences "script MEMORY snapshot" fn_assign 2 (fun b => [(455,bit (b 0)),(458,bit (b 1))])
    (fun b => ["snapshot","replace"] ++
      if b 0 then [] else ["regions","empty"] ++ if b 1 then [] else ["keep"])
    [(453,"::snapshots","snapshot"),(454,"::replace","replace"),(456,"::regions","regions"),
     (457,"::is_empty","empty"),(460,"::keep_allocated","keep")]
    {entry := 453, stop := [462]} [455,458]
  rejectChanges data_fn_assign snapshot [
    (454,"_639",.call "core::mem::replace" [.move "_640" .other,.move "_639" .other]),
    (455,"_644",.use (.bool false)),
    (457,"_645",.use (.bool true)),
    (460,"_653",.other "&_115"),
    (460,"_649",.call "bald_layout_script_empty::keep_allocated"
      [.move "_652" .other,.move "_650" .other])]

def restarts : IO Unit := do
  require fn_assign [(173,"::eq"),(175,"::eq"),(180,"::is_some_and"),(182,"::is_some")]
  reverseBranches bool_fn_assign HeaderFloor.deficit [164,166]
  reverseBranches bool_fn_assign HeaderFloor.update [448]
  rejectChanges data_fn_assign HeaderFloor.operands [
    (82,"_163",HeaderFloor.minimum "_164" "_192"),
    (167,"_378",maximum "_379" "_380"),
    (168,"_373",.binary .le (.move "_377" .u64) (.move "_378" .u64)),
    (171,"_382",.use (.bool false)),
    (449,"_624",maximum "_625" "_626"),
    (450,"_131",.use (.copy "_368" .u64))]
  let same := [0,2,4,6]
  decisions "script snapshot" fn_same 4
    (fun b => same.zipIdx.map fun (pc,i) => (pc,bit (b i)))
    (fun b => Mir.same (b 0) (b 1) (b 2) (b 3) true)
    [(7,"::eq",true),(14,"const false",false)] {} same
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
    (177,"_393",.other "&_125"),
    (185,"_408",.use (.copy "_95" .u64)),
    (451,"_632",.use (.copy "_95" .u64)),
    (452,"_634",.other "&two-phase-mut _126"),
    (453,"_107",.use (.copy "_107" .u64)),
    (369,"_606",maximum "_607" "_608"),
    (370,"_603",.call "core::option::{core::option::Option<T>}::map_or"
      [.move "_604" .other,.move "_607" .u64,.move "_609" .other])]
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
  IO.println "Checked script convergence, header capacity, both reserves, MEMORY snapshots and 30 reversed branches."
