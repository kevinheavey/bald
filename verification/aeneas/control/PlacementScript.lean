import Decision
import BooleanChanges
import HeaderFloor
import Operands
import Control_bald_layout_script_pass
import Control_bald_script_operators
import DynPlaceScriptMir

/-! The script pass asks whether the new snapshot is stable and whether
a two-cycle forces a segment floor. End each region at the next phase of
the Rust loop. Read all comparisons and the two maxima at their own sites. The plan uses the reserved
header count as a cap in the absence of an explicit PHDRS list. -/
open Aeneas.Control.Data Observe Control_bald_layout_script_pass Control_bald_script_operators
open Relr.Dynamic.Place.Script

namespace ScriptPass

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def maximum (a b : String) := Rhs.call "core::cmp::impls::{impl core::cmp::Ord for u64}::max"
  [.move a .u64,.move b .u64]

def tests (t : Table) := writes t [
  (40,"_131",.construct "core::ops::range::Range<i32>" none [.int .i32 0,.int .i32 Mir.passes]),
  (165,"_376",.binary .eq (.move "_377" .u64) (.move "_378" .u64)),
  (170,"_385",.binary .eq (.move "_386" .u64) (.move "_387" .u64)),
  (177,"_401",.use (.copy "_301" .usize)),
  (177,"_400",.cast .u64 (.move "_401" .usize)),
  (177,"_402",.use (.copy "_107" .u64)),
  (177,"_399",.binary .eq (.move "_400" .u64) (.move "_402" .u64)),
  (180,"_404",.use (.copy "_122" .u64)),
  (180,"_403",.binary .ne (.move "_404" .u64) (.int .u64 0)),
  (181,"_406",.use (.copy "_301" .usize)),
  (181,"_405",.cast .u64 (.move "_406" .usize)),
  (181,"_407",.use (.copy "_107" .u64)),
  (181,"_374",.binary .le (.move "_405" .u64) (.move "_407" .u64)),
  (80,"_192",.use (.copy "_158" .u64)),
  (81,"_195",.binary (.mul .panic) (.copy "_192" .u64) (.copy "_193" .u64)),
  (81,"_191",.use (.move "_195" .u64)),
  (81,"_196",.binary (.add .panic) (.copy "_189" .u64) (.copy "_191" .u64)),
  (81,"_188",.use (.move "_196" .u64)),
  (356,"_603",.use (.copy "_152" .u64)),
  (356,"_604",.use (.copy "_158" .u64)),
  (356,"_602",.call "core::cmp::impls::{impl core::cmp::Ord for u64}::min"
    [.move "_603" .u64,.move "_604" .u64]),
  (357,"_599",.call "core::option::{core::option::Option<T>}::map_or"
    [.move "_600" .other,.move "_602" .u64,.move "_605" .other]),
  (358,"_606",.use (.copy "_188" .u64)),
  (358,"_597",.construct "bald_layout_script_order::Plan" none [
    .move "_598" .other,.move "_599" .u64,.move "_606" .u64,.move "_607" .u64,.move "_608" .u64,
    .move "_609" .other,.move "_610" .other,.move "_611" .other,.move "_612" .other,
    .move "_613" .other,.move "_614" .other,.move "_615" .other]),
  (432,"_625",.cast .u64 (.move "_626" .usize)),
  (432,"_631",.use (.copy "_625" .u64)),
  (432,"_630",.construct "core::option::Option<u64>" (some 1) [.move "_631" .u64]),
  (434,"_633",.use (.copy "_625" .u64)),
  (434,"_634",.use (.copy "_107" .u64)),
  (434,"_632",.binary .ne (.move "_633" .u64) (.move "_634" .u64)),
  (435,"_637",.use (.copy "_122" .u64)),
  (435,"_638",.use (.copy "_107" .u64)),
  (435,"_636",maximum "_637" "_638"),
  (436,"_639",.use (.copy "_625" .u64)),
  (436,"_635",maximum "_636" "_639"),
  (437,"_122",.use (.move "_635" .u64)),
  (440,"_642",maximum "_643" "_644")]

theorem comparisons : tests data_fn_assign := by decide +kernel

/-- Evaluate the default passed to Option.map_or when PHDRS is absent. -/
def headerCount (t : Table) (requested reserved : Nat) : Option Nat := do
  let some (.use x) := at? t 356 "_603" | none
  let some (.use y) := at? t 356 "_604" | none
  let env := [("_152",requested),("_158",reserved)]
  let some (.u64,n) := argValue env x | none
  let some (.u64,m) := argValue env y | none
  let some (.call "core::cmp::impls::{impl core::cmp::Ord for u64}::min" [a,b]) :=
    at? t 356 "_602" | none
  let args := [("_603",n),("_604",m)]
  let some (.u64,left) := argValue args a | none
  let some (.u64,right) := argValue args b | none
  let some (.call "core::option::{core::option::Option<T>}::map_or" [_,defaultCount,_]) :=
    at? t 357 "_599" | none
  let some (.u64,count) := argValue [("_602",min left right)] defaultCount | none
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
  (441,"_648",.other "&mut _115"),
  (441,"_647",.other "&two-phase-mut (*_648)"),
  (441,"_650",.other "&(*_2) with_metadata(read _2.metadata)"),
  (441,"_649",.call "bald_layout_script_empty::snapshots" [.move "_650" .other]),
  (442,"_646",.call "core::mem::replace" [.move "_647" .other,.move "_649" .other]),
  (443,"_651",.use (.copy "_20" .bool)),
  (444,"_655",.other "&(*_9)"),
  (444,"_654",.call "bald_script_sections::{bald_script_sections::Sections}::regions"
    [.move "_655" .other]),
  (445,"_653",.other "&(*_654) with_metadata(read _654.metadata)"),
  (445,"_652",.call "core::slice::{[T]}::is_empty" [.move "_653" .other]),
  (448,"_658",.other "&mut _115"),
  (448,"_657",.other "&two-phase-mut (*_658)"),
  (448,"_660",.other "&_646"),
  (448,"_659",.other "&(*_660)"),
  (448,"_656",.call "bald_layout_script_empty::keep_allocated"
    [.move "_657" .other,.move "_659" .other])]

theorem snapshot_args : snapshot data_fn_assign ∧
    bool_fn_assign.edge? 443 = some (.branch (.move "_651" .bool) 450 444) ∧
    bool_fn_assign.edge? 446 = some (.branch (.move "_652" .bool) 447 448) := by decide +kernel

def allocation : IO Unit := do
  sequences "script MEMORY snapshot" fn_assign 2 (fun b => [(443,bit (b 0)),(446,bit (b 1))])
    (fun b => ["snapshot","replace"] ++
      if b 0 then [] else ["regions","empty"] ++ if b 1 then [] else ["keep"])
    [(441,"::snapshots","snapshot"),(442,"::replace","replace"),(444,"::regions","regions"),
     (445,"::is_empty","empty"),(448,"::keep_allocated","keep")]
    {entry := 441, stop := [450]} [443,446]
  rejectChanges data_fn_assign snapshot [
    (442,"_646",.call "core::mem::replace" [.move "_647" .other,.move "_646" .other]),
    (443,"_651",.use (.bool false)),
    (445,"_652",.use (.bool true)),
    (448,"_660",.other "&_115"),
    (448,"_656",.call "bald_layout_script_empty::keep_allocated"
      [.move "_659" .other,.move "_657" .other])]

def restarts : IO Unit := do
  require fn_assign [(166,"::eq"),(168,"::eq"),(172,"::is_some_and"),(174,"::is_some"),(432,"::eq")]
  reverseBranches bool_fn_assign HeaderFloor.deficit [157,159]
  reverseBranches bool_fn_assign HeaderFloor.update [429]
  rejectChanges data_fn_assign HeaderFloor.operands [
    (78,"_158",HeaderFloor.minimum "_159" "_187"),
    (160,"_371",maximum "_372" "_373"),
    (161,"_366",.binary .le (.move "_370" .u64) (.move "_371" .u64)),
    (164,"_375",.use (.bool false)),
    (430,"_619",maximum "_620" "_621"),
    (431,"_126",.use (.copy "_361" .u64))]
  let same := [0,2,4,6]
  decisions "script snapshot" fn_same 4
    (fun b => same.zipIdx.map fun (pc,i) => (pc,bit (b i)))
    (fun b => Mir.same (b 0) (b 1) (b 2) (b 3) true)
    [(7,"::eq",true),(14,"const false",false)] {} same
  let gates := [164,165,167,169,170,173,175,177,180]
  decisions "settled" fn_assign 9
    (fun b => gates.zipIdx.map fun (pc,i) => (pc,bit (b i)))
    (fun b =>
      let answer := fun below => Mir.done (b 0) (b 1) (b 2) (b 3) (b 4)
        (b 5) (b 6) (b 7) (b 8) below
      (answer false, answer true))
    [(179,"const true",(true,true)), (181,"<=",(false,true)),
     (182,"const false",(false,false)), (190,"const false",(false,false))]
    {entry := 164,stop := [191]} gates
  sequences "segment floor" fn_assign 2 (fun b => [(433,bit (b 0)), (434,bit (b 1))])
    (fun b =>
      let n := if b 1 then 8 else 9
      if Mir.bump 3 n 9 (if b 0 then some 9 else none) == 3 then []
      else ["floor","actual","store"])
    [(435,"::max","floor"),(436,"::max","actual"),(437,"move _635","store")]
    {entry := 433, stop := [440]} [433,434]
  rejectChanges data_fn_assign tests [
    (40,"_131",.construct "core::ops::range::Range<i32>" none [.int .i32 0,.int .i32 7]),
    (181,"_374",.binary .lt (.move "_405" .u64) (.move "_407" .u64)),
    (356,"_602",maximum "_603" "_604"),
    (357,"_599",.call "core::option::{core::option::Option<T>}::map_or"
      [.move "_600" .other,.move "_603" .u64,.move "_605" .other]),
    (436,"_635",maximum "_636" "_638")]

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
  IO.println "Checked script convergence, header capacity, floor updates, MEMORY snapshots and 30 reversed branches."
