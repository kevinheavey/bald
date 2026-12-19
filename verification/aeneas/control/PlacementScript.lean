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
  (353,"_600",.use (.copy "_152" .u64)),
  (353,"_601",.use (.copy "_158" .u64)),
  (353,"_599",.call "core::cmp::impls::{impl core::cmp::Ord for u64}::min"
    [.move "_600" .u64,.move "_601" .u64]),
  (354,"_596",.call "core::option::{core::option::Option<T>}::map_or"
    [.move "_597" .other,.move "_599" .u64,.move "_602" .other]),
  (355,"_603",.use (.copy "_188" .u64)),
  (355,"_594",.construct "bald_layout_script_order::Plan" none [
    .move "_595" .other,.move "_596" .u64,.move "_603" .u64,.move "_604" .u64,.move "_605" .u64,
    .move "_606" .other,.move "_607" .other,.move "_608" .other,.move "_609" .other,
    .move "_610" .other,.move "_611" .other,.move "_612" .other]),
  (429,"_622",.cast .u64 (.move "_623" .usize)),
  (429,"_628",.use (.copy "_622" .u64)),
  (429,"_627",.construct "core::option::Option<u64>" (some 1) [.move "_628" .u64]),
  (431,"_630",.use (.copy "_622" .u64)),
  (431,"_631",.use (.copy "_107" .u64)),
  (431,"_629",.binary .ne (.move "_630" .u64) (.move "_631" .u64)),
  (432,"_634",.use (.copy "_122" .u64)),
  (432,"_635",.use (.copy "_107" .u64)),
  (432,"_633",maximum "_634" "_635"),
  (433,"_636",.use (.copy "_622" .u64)),
  (433,"_632",maximum "_633" "_636"),
  (434,"_122",.use (.move "_632" .u64)),
  (437,"_639",maximum "_640" "_641")]

theorem comparisons : tests data_fn_assign := by decide +kernel

/-- Evaluate the default passed to Option.map_or when PHDRS is absent. -/
def headerCount (t : Table) (requested reserved : Nat) : Option Nat := do
  let some (.use x) := at? t 353 "_600" | none
  let some (.use y) := at? t 353 "_601" | none
  let env := [("_152",requested),("_158",reserved)]
  let some (.u64,n) := argValue env x | none
  let some (.u64,m) := argValue env y | none
  let some (.call "core::cmp::impls::{impl core::cmp::Ord for u64}::min" [a,b]) :=
    at? t 353 "_599" | none
  let args := [("_600",n),("_601",m)]
  let some (.u64,left) := argValue args a | none
  let some (.u64,right) := argValue args b | none
  let some (.call "core::option::{core::option::Option<T>}::map_or" [_,defaultCount,_]) :=
    at? t 354 "_596" | none
  let some (.u64,count) := argValue [("_599",min left right)] defaultCount | none
  return count

theorem fitsTable (requested reserved : Nat) :
    headerCount data_fn_assign requested reserved = some (min requested reserved) ∧
    min requested reserved ≤ reserved := by
  exact ⟨rfl, Nat.min_le_right _ _⟩

def restarts : IO Unit := do
  require fn_assign [(166,"::eq"),(168,"::eq"),(172,"::is_some_and"),(174,"::is_some"),(429,"::eq")]
  reverseBranches bool_fn_assign HeaderFloor.deficit [157,159]
  reverseBranches bool_fn_assign HeaderFloor.update [426]
  rejectChanges data_fn_assign HeaderFloor.operands [
    (78,"_158",HeaderFloor.minimum "_159" "_187"),
    (160,"_371",maximum "_372" "_373"),
    (161,"_366",.binary .le (.move "_370" .u64) (.move "_371" .u64)),
    (164,"_375",.use (.bool false)),
    (427,"_616",maximum "_617" "_618"),
    (428,"_126",.use (.copy "_361" .u64))]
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
  sequences "segment floor" fn_assign 2 (fun b => [(430,bit (b 0)), (431,bit (b 1))])
    (fun b =>
      let n := if b 1 then 8 else 9
      if Mir.bump 3 n 9 (if b 0 then some 9 else none) == 3 then []
      else ["floor","actual","store"])
    [(432,"::max","floor"),(433,"::max","actual"),(434,"move _632","store")]
    {entry := 430, stop := [437]} [430,431]
  rejectChanges data_fn_assign tests [
    (40,"_131",.construct "core::ops::range::Range<i32>" none [.int .i32 0,.int .i32 7]),
    (181,"_374",.binary .lt (.move "_405" .u64) (.move "_407" .u64)),
    (353,"_599",maximum "_600" "_601"),
    (354,"_596",.call "core::option::{core::option::Option<T>}::map_or"
      [.move "_597" .other,.move "_600" .u64,.move "_602" .other]),
    (433,"_632",maximum "_633" "_635")]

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
  IO.println "Checked script convergence, header capacity, floor updates and 28 reversed branches."
