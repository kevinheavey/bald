import Control_bald_output_dyn_records
import Control_bald_got_types
import Decision
import Operands
import DynFlowMir

/-! The TLS writer has three cuts. First it selects the strategy, then
the checked fast writer returns an outcome, or one ordinary entry is
processed through a complete loop iteration. -/
open Aeneas.Control.Data Control_bald_output_dyn_records Control_bald_got_types
open Relr.Dynamic Relr.Dynamic.Flow Observe
set_option maxRecDepth 8192

namespace FlowSlots

def strat : Path → String
  | .fast => "fast"
  | .ordinary => "ordinary"
  | .skip => "skip"
  | .sizeError => "size"
  | .offsetError => "offset"
  | .boundsError => "bounds"

def cfg (b : Bits) : Cfg := ⟨7,13,b 0,b 1,b 2,b 3,b 4⟩

def route : IO Unit := do
  decisions "local TLS module" fn_own 2
    (fun b => [(0,bit (b 0)), (2,bit (b 1)), (4,"false"), (7,"false"), (10,"false"), (14,"false")])
    (fun b => CfgMir.own {cfg b with shared := b 0, lld := b 1})
    [(1,"const true",true), (12,"const true",false), (16,"const false",true)] {} [0,2]
  let e : Entry := ⟨.tp,0,true,1,7,0,0,false,false⟩
  decisions "TLS strategy" fn_tls 3
    (fun b => [(1,bit (b 1)),(3,bit (b 0)),(5,"false"),(8,bit (b 2))])
    (fun b =>
      let n := if b 2 then 64 else 63
      strat (CfgMir.route (cfg b) (b 1) 8 0 1536
        ((List.range n).map fun i => {e with slot := i*8})))
    [(2,"::Ok","skip"),(32,"::into_iter","ordinary"),(10,"::symbolic_tpoff","fast")]
    {stop := [11,33]} [1,3,8]
  decisions "TLS fast checks" fn_fast 4
    (fun b => [(1,arm (b 0) "Some" "*"), (7,residual (b 1)), (12,residual (b 2)), (17,residual (b 3))])
    (fun b => if !b 0 then "ordinary" else if b 1 then "size" else if b 2 then "offset"
      else if b 3 then "bounds" else "fast")
    [(75,"const false","ordinary"),(61,"::from_residual","size"),(48,"::from_residual","offset"),
     (36,"::from_residual","bounds"),(19,"::as_chunks_mut","fast")] {stop := [20]} [1,7,12,17]
  decisions "fast result" fn_tls 2
    (fun b => [(12,residual (b 0)),(13,bit (b 1))])
    (fun b => if b 0 then "error" else if b 1 then "done" else "ordinary")
    [(18,"::from_residual","error"),(15,"::Ok","done"),(32,"::into_iter","ordinary")]
    {entry := 11,stop := [33]} [12,13]
  decisions "fast iterator" fn_fast 1 (fun b => [(24,arm (b 0) "Some" "None")]) (· 0)
    [(25,"const true",false),(31,"::copy_from_slice",true)] {entry := 24, stop := [23]} [24]
  decisions "ordinary iterator" fn_tls 1 (fun b => [(35,arm (b 0) "Some" "None")]) (· 0)
    [(36,"::Ok",false),(37,"const PLT",true)] {entry := 35, stop := [38,43]} [35]

def row : Emit.Request → String
  | .tp .. => "TP"
  | .tpLocal .. => "local TP"
  | .dtp .. => "DTP"
  | .moduleId .. => "module"
  | .moduleOff .. => "offset"
  | .own .. => "own"
  | .ld .. => "LD"
  | .desc .. => "descriptor"
  | .descLocal .. => "local descriptor"
  | _ => "unexpected"

def slots : IO Unit := do
  let cases : List (Kind × String × List Nat) := [
    (.addr,"Addr",[]), (.addrAt,"AddrAt",[]), (.tp,"TpOff",[37,61,80]),
    (.tpAt,"TpOffAt",[50]), (.gd,"TlsIndex",[122,161,163]),
    (.ld,"TlsLdIndex",[185,187]), (.desc,"TlsDesc",[251,257,262]),
    (.dtp,"DtpOff",[216]), (.dtpAt,"DtpOffAt",[213])]
  for (k,tag,sensitive) in cases do
    let desc := k == .desc
    let e (b : Bits) : Entry := ⟨k,9,true,if b 5 then 1 else 0,3,17,11,b 6,b 7⟩
    let query (b : Bits) : Choices :=
      let resolved := residual ((k == .tpAt || k == .dtpAt) && !(b 6 && b 7))
      let sym := arm (b 5) "Some" "*"
      let own := bit (CfgMir.own (cfg b))
      let descriptor := arm desc "TlsDesc" "*"
      [(37,bit (b 0)),(38,descriptor),(41,bit desc),(44,tag),
       (45,"*"),(50,resolved),(53,"*"),(56,"false"),(61,sym),(65,"Continue"),
       (80,bit (b 2)),(84,"false"),(90,"Continue"),
       (122,sym),(126,"Continue"),(133,"Continue"),(161,bit (b 1)),(163,own),(166,"Continue"),
       (185,bit (b 1)),(187,own),(191,"Continue"),
       (213,resolved),(216,sym),(221,"Continue"),
       (251,bit (b 0)),(252,descriptor),(255,bit desc),(257,bit (b 4)),
       (262,arm (b 5) "Some" "None"),(268,"*"),(271,"false"),(277,"Continue")]
    sequences ("TLS " ++ tag) fn_tls 8 query
      (fun b =>
        let out := CfgMir.slot (cfg b) (e b)
        (out.rows.map row).flatMap (fun x =>
          if x == "descriptor" || x == "local descriptor" then [x,"store"] else [x]) ++
          if out.failed then ["missing"] else [])
      [(63,"::put","TP"),(88,"::put","local TP"),(108,"::from_residual","missing"),
       (124,"::put","module"),(131,"::put","offset"),(164,"::put","own"),(189,"::put","LD"),
       (219,"::put","DTP"),(238,"::from_residual","missing"),(263,"::got_target_value","local descriptor"),
       (266,"::get","descriptor"),(275,"::put","store")] {entry := 37,stop := [34]} sensitive

def threshold (t : Table) := writes t [
    (8,"_12",.binary .ge (.move "_13" .usize) (.int .usize 64))]

theorem useFast : threshold data_fn_tls := by decide +kernel

end FlowSlots

def main : IO Unit := do
  FlowSlots.route
  FlowSlots.slots
  rejectChanges data_fn_tls FlowSlots.threshold [
    (8,"_12",.binary .ge (.move "_13" .usize) (.int .usize 65))]
  IO.println "Checked the fast TLS path and 2,304 ordinary TLS writer paths."
