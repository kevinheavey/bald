import Control_bald_output_dyn_records
import Control_bald_got_types
import Decision
import Operands
import DynFlowMir

/-! When this module gets its number from the loader, and what the fast writer of
TLS records checks. `dyn_flow_native.py` runs the ordinary writer. -/
open Aeneas.Control.Data Control_bald_output_dyn_records Control_bald_got_types
open Relr.Dynamic Relr.Dynamic.Flow Observe
set_option maxRecDepth 8192

namespace FlowSlots

def cfg (b : Bits) : Cfg := ⟨7,13,b 0,b 1,b 2,b 3,b 4⟩

def route : IO Unit := do
  decisions "local TLS module" fn_own 2
    (fun b => [(0,bit (b 0)), (2,bit (b 1)), (4,"false"), (7,"false"), (10,"false"), (14,"false")])
    (fun b => CfgMir.own {cfg b with shared := b 0, lld := b 1})
    [(1,"const true",true), (12,"const true",false), (16,"const false",true)] {} [0,2]
  decisions "TLS fast checks" fn_fast 4
    (fun b => [(1,arm (b 0) "Some" "*"), (7,residual (b 1)), (12,residual (b 2)), (17,residual (b 3))])
    (fun b => if !b 0 then "ordinary" else if b 1 then "size" else if b 2 then "offset"
      else if b 3 then "bounds" else "fast")
    [(75,"const false","ordinary"),(61,"::from_residual","size"),(48,"::from_residual","offset"),
     (36,"::from_residual","bounds"),(19,"::as_chunks_mut","fast")] {stop := [20]} [1,7,12,17]
  decisions "fast iterator" fn_fast 1 (fun b => [(24,arm (b 0) "Some" "None")]) (· 0)
    [(25,"const true",false),(31,"::copy_from_slice",true)] {entry := 24, stop := [23]} [24]

end FlowSlots

def main : IO Unit := do
  FlowSlots.route
  IO.println "Checked the number of this module and the fast TLS path."
