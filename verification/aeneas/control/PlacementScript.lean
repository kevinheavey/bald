import Decision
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
  (165,"_375",.binary .eq (.move "_376" .u64) (.move "_377" .u64)),
  (170,"_384",.binary .eq (.move "_385" .u64) (.move "_386" .u64)),
  (177,"_400",.use (.copy "_300" .usize)),
  (177,"_399",.cast .u64 (.move "_400" .usize)),
  (177,"_401",.use (.copy "_107" .u64)),
  (177,"_398",.binary .eq (.move "_399" .u64) (.move "_401" .u64)),
  (180,"_403",.use (.copy "_122" .u64)),
  (180,"_402",.binary .ne (.move "_403" .u64) (.int .u64 0)),
  (181,"_405",.use (.copy "_300" .usize)),
  (181,"_404",.cast .u64 (.move "_405" .usize)),
  (181,"_406",.use (.copy "_107" .u64)),
  (181,"_373",.binary .le (.move "_404" .u64) (.move "_406" .u64)),
  (80,"_192",.use (.copy "_158" .u64)),
  (81,"_195",.binary (.mul .panic) (.copy "_192" .u64) (.copy "_193" .u64)),
  (81,"_191",.use (.move "_195" .u64)),
  (81,"_196",.binary (.add .panic) (.copy "_189" .u64) (.copy "_191" .u64)),
  (81,"_188",.use (.move "_196" .u64)),
  (353,"_599",.use (.copy "_152" .u64)),
  (353,"_600",.use (.copy "_158" .u64)),
  (353,"_598",.call "core::cmp::impls::{impl core::cmp::Ord for u64}::min"
    [.move "_599" .u64,.move "_600" .u64]),
  (354,"_595",.call "core::option::{core::option::Option<T>}::map_or"
    [.move "_596" .other,.move "_598" .u64,.move "_601" .other]),
  (355,"_602",.use (.copy "_188" .u64)),
  (355,"_593",.construct "bald_layout_script_order::Plan" none [
    .move "_594" .other,.move "_595" .u64,.move "_602" .u64,.move "_603" .u64,.move "_604" .u64,
    .move "_605" .other,.move "_606" .other,.move "_607" .other,.move "_608" .other,
    .move "_609" .other,.move "_610" .other,.move "_611" .other]),
  (426,"_620",.cast .u64 (.move "_621" .usize)),
  (426,"_626",.use (.copy "_620" .u64)),
  (426,"_625",.construct "core::option::Option<u64>" (some 1) [.move "_626" .u64]),
  (428,"_628",.use (.copy "_620" .u64)),
  (428,"_629",.use (.copy "_107" .u64)),
  (428,"_627",.binary .ne (.move "_628" .u64) (.move "_629" .u64)),
  (429,"_632",.use (.copy "_122" .u64)),
  (429,"_633",.use (.copy "_107" .u64)),
  (429,"_631",maximum "_632" "_633"),
  (430,"_634",.use (.copy "_620" .u64)),
  (430,"_630",maximum "_631" "_634"),
  (431,"_122",.use (.move "_630" .u64)),
  (434,"_637",maximum "_638" "_639")]

theorem comparisons : tests data_fn_assign := by decide +kernel

/-- Evaluate the default passed to Option.map_or when PHDRS is absent. -/
def headerCount (t : Table) (requested reserved : Nat) : Option Nat := do
  let some (.use x) := at? t 353 "_599" | none
  let some (.use y) := at? t 353 "_600" | none
  let env := [("_152",requested),("_158",reserved)]
  let some (.u64,n) := argValue env x | none
  let some (.u64,m) := argValue env y | none
  let some (.call "core::cmp::impls::{impl core::cmp::Ord for u64}::min" [a,b]) :=
    at? t 353 "_598" | none
  let args := [("_599",n),("_600",m)]
  let some (.u64,left) := argValue args a | none
  let some (.u64,right) := argValue args b | none
  let some (.call "core::option::{core::option::Option<T>}::map_or" [_,defaultCount,_]) :=
    at? t 354 "_595" | none
  let some (.u64,count) := argValue [("_598",min left right)] defaultCount | none
  return count

theorem fitsTable (requested reserved : Nat) :
    headerCount data_fn_assign requested reserved = some (min requested reserved) ∧
    min requested reserved ≤ reserved := by
  exact ⟨rfl, Nat.min_le_right _ _⟩

def restarts : IO Unit := do
  require fn_assign [(166,"::eq"),(168,"::eq"),(172,"::is_some_and"),(174,"::is_some"),(426,"::eq")]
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
  sequences "segment floor" fn_assign 2 (fun b => [(427,bit (b 0)), (428,bit (b 1))])
    (fun b =>
      let n := if b 1 then 8 else 9
      if Mir.bump 3 n 9 (if b 0 then some 9 else none) == 3 then []
      else ["floor","actual","store"])
    [(429,"::max","floor"),(430,"::max","actual"),(431,"move _630","store")]
    {entry := 427, stop := [434]} [427,428]
  rejectChanges data_fn_assign tests [
    (40,"_131",.construct "core::ops::range::Range<i32>" none [.int .i32 0,.int .i32 7]),
    (181,"_373",.binary .lt (.move "_404" .u64) (.move "_406" .u64)),
    (353,"_598",maximum "_599" "_600"),
    (354,"_595",.call "core::option::{core::option::Option<T>}::map_or"
      [.move "_596" .other,.move "_599" .u64,.move "_601" .other]),
    (430,"_630",maximum "_631" "_633")]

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
  ScriptPass.restarts
  ScriptPass.arithmetic
  IO.println "Checked script convergence, header capacity, floor updates and 25 reversed branches."
