import Control_bald_got_types
import Control_bald_reloc
import Control_bald_reloc_scan
import Control_bald_output_dyn_records
import Decision
import ElfExpr
import DynFlowMir

/-! GOT insertion and the contiguous symbolic TLS fast path. At each
iterator boundary, supply one answer for lookup, occupancy or a checked
operation. The normal successors and events come from Aeneas. -/
open Aeneas.Control Aeneas.Control.Data Control_bald_got_types
open Control_bald_reloc Control_bald_reloc_scan Control_bald_output_dyn_records
open Observe Relr.Dynamic.Flow
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace GotFlow

def kinds : List (Kind × String) := [(.addr,"Addr"),(.addrAt,"AddrAt"),(.tp,"TpOff"),
  (.tpAt,"TpOffAt"),(.gd,"TlsIndex"),(.ld,"TlsLdIndex"),(.desc,"TlsDesc"),
  (.dtp,"DtpOff"),(.dtpAt,"DtpOffAt")]

def entry (k : Kind) (globalTarget interposable : Bool) : Entry :=
  ⟨k,8,globalTarget,if interposable then 1 else 0,3,7,9,true,true⟩

def someArm (yes : Bool) := arm yes "Some" "*"
def globalArm (yes : Bool) := arm yes "Global" "*"

def indexMode : List (Nat × String) := [(0,"Global"),(1,"Local"),(2,"ThreadOffsets")]

def inserted : Insert → String
  | .duplicate => "skip"
  | .dense => "dense"
  | .sparse => "sparse"

def insertions : IO Unit := do
  require fn_insertCell [(0,"::get_mut")]
  require fn_reserveCell [(0,"::thread_offset_mut")]
  rejectExchange fn_thread 0 "Global" "ThreadOffsets" [[false]]
    [(1,"::None",false),(3,"::index",true)] {choices := [[(0,"Global")]]}
  for (mode,tag) in indexMode do
    check "thread offset index" fn_thread [[mode == 2]]
      [(1,"::None",false),(3,"::index",true)] [] {choices := [[(0,tag)]]}
    decisions "indexed addresses" fn_indexed 2
      (fun b => [(0,bit (b 0)),(2,someArm (b 1)),(3,if mode == 2 then "*" else tag),
        (6,bit (b 1 && mode != 2))])
      (fun b => CfgMir.indexed (b 0) (b 1) true mode)
      [(7,"::is_empty",true),(11,"const false",false)]
    for (k,label) in kinds do
      let offer (b : Bits) : Offer := ⟨entry k (b 0) true,b 1,b 2,b 3,b 4⟩
      let dense (b : Bits) := (k == .addr && b 1) || (k == .tp && b 0 && mode == 2 && b 2)
      let desc := k == .desc
      sequences ("GOT " ++ label) fn_add 5 (fun b =>
        [(0,label),(4,arm (b 0) "Global" "Local"),(9,someArm (dense b)),(11,bit (b 3)),
         (16,arm (b 4) "Vacant" "*"),(18,arm desc "TlsDesc" "*"),(21,bit desc)])
        (fun b => [(if k == .addr then "address" else if k == .tp && b 0 then "thread" else "map"),
          inserted (CfgMir.insert mode (offer b))])
        [(2,"::and_then","address"),(6,"::and_then","thread"),(8,"::None","map"),
         (12,"const false","skip"),(13,"const true","dense"),(23,"const true","sparse"),
         (24,"const false","skip")] {stop := [25]} [9]
  sequences "GOT append" fn_add 1 (fun b => [(25,bit (b 0))])
    (fun b => if b 0 then ["append"] else []) [(26,"::push","append")]
    {entry := 25,stop := [27]} [25]

def targets : IO Unit := do
  for (tag,direct,withAddend) in [("Address","Addr","AddrAt"),("ThreadOffset","TpOff","TpOffAt"),
      ("ModuleOffset","DtpOff","DtpOffAt")] do
    let pc := if tag == "Address" then 1 else if tag == "ThreadOffset" then 5 else 3
    rejectExchange fn_target pc direct withAddend [["zero"]]
      [(7,"const 0i64","zero"),(12,"::copied","lookup")]
      {stop := [24,25], choices := [[(0,tag),(pc,direct),(10,"Continue")]]}
    decisions "GOT entry target" fn_target 2
      (fun b => [(0,tag),(pc,if b 0 then withAddend else direct),(10,residual (!b 1))])
      (fun b => if b 0 then (if b 1 then "lookup" else "missing") else "zero")
      [(7,"const 0i64","zero"),(12,"::copied","lookup"),(14,"::from_residual","missing")]
      {stop := [24,25]} [10]
  decisions "GOT target value" fn_value 1 (fun b => [(0,arm (b 0) "Global" "Local")])
    (fun b => CfgMir.value (b 0) 1 2) [(2,"::resolved_value",1),(6,"::resolved_value",2)] {} [0]
  decisions "GOT symbol" fn_symbol 1 (fun b => [(0,globalArm (b 0))])
    (fun b => CfgMir.symbol (entry .tp (b 0) true))
    [(2,"GF_INTERPOSABLE",true),(5,"::None",false)] {} [0]
  decisions "fast path predicate" fn_bound 2 (fun b => [(0,globalArm (b 0)),(4,bit (b 1))])
    (fun b => CfgMir.bound (entry .tp (b 0) (b 1)))
    [(5,"const true",true),(8,"const false",false)] {} [0,4]
  require fn_populated [(0,"GF_INTERPOSABLE"),(1,"!= const 0u8")]
  require fn_span [(1,"::first"), (6,"::enumerate"), (7,"::all")]
  decisions "contiguous slots" fn_spanSlot 2
    (fun b => [(0,arm (b 0) "TpOff" "*"),(2,bit (b 1)),(6,bit (b 0 && b 1))])
    (fun b => CfgMir.spanSlot (entry (if b 0 then .tp else .addr) true (b 1)) 0 1)
    [(8,"move _15 == move _16",true),(10,"const false",false)] {} [6]
  decisions "symbolic offsets" fn_checked 2 (fun b => [(0,bit (b 0)),(4,residual (b 1))])
    (fun b => CfgMir.span (if b 0 then 4 else 8) (if b 1 then [] else [entry .tp true true]))
    [(1,"::None",false),(6,"::Some",true),(7,"::from_residual",false)] {} [0,4]

def spanAddress (first i : Nat) : Option Nat := do
  let e ← ElfExpr.trace data_fn_spanSlot [("(*(*_1)._1)",first), ("_4",i), ("(*(*_1)._2).word",8)]
    [(7,[17,20,19,21,22,18,16])]
  e.lookup "_16"

theorem address (first i : Nat) : spanAddress first i = some ((first + i*8) % 2^64) := by rfl

theorem guards : writes data_fn_checked [(0,"_3",.binary .ne (.move "_4" .u64) (.int .u64 8))] &&
    writes data_fn_interposable [(0,"_0",.binary (.shl .panic) (.int .u8 1) (.int .i32 0))] &&
    writes data_fn_symbol [
      (2,"_6",.binary .and (.move "_7" .u8) (.read "bald_reloc_scan::GF_INTERPOSABLE" .u8)),
      (2,"_5",.binary .ne (.move "_6" .u8) (.int .u8 0))] &&
    writes data_fn_add [(25,"_30",.use (.copy "_15" .bool))] := by decide +kernel

end GotFlow

def main : IO Unit := do
  GotFlow.insertions
  GotFlow.targets
  IO.println "Checked 864 GOT insertion paths, target lookups and symbolic TLS span selection."
