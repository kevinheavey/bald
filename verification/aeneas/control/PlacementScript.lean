import Decision
import Operands
import Control_bald_layout_script_pass
import Control_bald_script_operators
import DynPlaceScriptMir

/-! The script pass asks whether the new snapshot is stable and whether
a two-cycle forces a segment floor. End each region at the next phase of
the Rust loop. Read all comparisons and the two maxima at their own sites. -/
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
  (425,"_618",.cast .u64 (.move "_619" .usize)),
  (425,"_624",.use (.copy "_618" .u64)),
  (425,"_623",.construct "core::option::Option<u64>" (some 1) [.move "_624" .u64]),
  (427,"_626",.use (.copy "_618" .u64)),
  (427,"_627",.use (.copy "_107" .u64)),
  (427,"_625",.binary .ne (.move "_626" .u64) (.move "_627" .u64)),
  (428,"_630",.use (.copy "_122" .u64)),
  (428,"_631",.use (.copy "_107" .u64)),
  (428,"_629",maximum "_630" "_631"),
  (429,"_632",.use (.copy "_618" .u64)),
  (429,"_628",maximum "_629" "_632"),
  (430,"_122",.use (.move "_628" .u64)),
  (433,"_635",maximum "_636" "_637")]

theorem comparisons : tests data_fn_assign := by decide +kernel

def restarts : IO Unit := do
  require fn_assign [(166,"::eq"),(168,"::eq"),(172,"::is_some_and"),(174,"::is_some"),(425,"::eq")]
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
  sequences "segment floor" fn_assign 2 (fun b => [(426,bit (b 0)), (427,bit (b 1))])
    (fun b =>
      let n := if b 1 then 8 else 9
      if Mir.bump 3 n 9 (if b 0 then some 9 else none) == 3 then []
      else ["floor","actual","store"])
    [(428,"::max","floor"),(429,"::max","actual"),(430,"move _628","store")]
    {entry := 426, stop := [433]} [426,427]
  rejectChanges data_fn_assign tests [
    (40,"_131",.construct "core::ops::range::Range<i32>" none [.int .i32 0,.int .i32 7]),
    (181,"_373",.binary .lt (.move "_404" .u64) (.move "_406" .u64)),
    (429,"_628",maximum "_629" "_631")]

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
  IO.println "Checked script convergence, floor updates and 25 reversed branches."
