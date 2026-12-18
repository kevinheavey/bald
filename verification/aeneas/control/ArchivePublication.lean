import Decision
import Operands
import Control_bald_resolve_extract_symbols
import Control_bald_resolve_extract_seed_inputs
import Control_bald_resolve_extract_speculate
import Control_bald_resolve_lazy_table

/-! Speculative workers publish a maximum at the name and the optional plain
alias. Only the greatest definition may use the conditional store in shared
mode. The standalone queue proof reasons about interleavings of those events. -/
open Aeneas.Control Aeneas.Control.Data Observe
open Control_bald_resolve_extract_speculate Control_bald_resolve_lazy_table

namespace ArchivePublication
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

private def atomic (op : String) (args : List Arg) := Rhs.call
  ("core::sync::atomic::{core::sync::atomic::Atomic<u8, core::sync::atomic::private::Align1<u8>>}::" ++ op) args

private def write (op dest value order : String) :=
  atomic op [.move dest .other,.move value .u8,.move order .other]

private def relaxed := Rhs.construct "core::sync::atomic::Ordering" (some 0) []

private def byte (pc : Nat) (field state discr cast : String) : List Definition :=
  [(pc,state,.use (.copy field .other)),(pc,discr,.other ("@discriminant(" ++ state ++ ")")),
   (pc,cast,.cast .u8 (.move discr .u8))]

def conditional (t : Table) := writes t (
  byte 1 "_2" "_8" "_9" "_7" ++ byte 2 "_2" "_14" "_15" "_13" ++ [
    (0,"_4",.other "&(*_1)"), (0,"_5",relaxed),
    (0,"_3",atomic "load" [.move "_4" .other,.move "_5" .other]),
    (1,"_10",.use (.copy "_3" .u8)),(1,"_6",.binary .gt (.move "_7" .u8) (.move "_10" .u8)),
    (2,"_12",.other "&(*_1)"),(2,"_16",relaxed),(2,"_11",write "store" "_12" "_13" "_16")])

def shared (t : Table) := writes t (
  byte 1 "_3" "_10" "_11" "_9" ++ byte 7 "_3" "_27" "_28" "_26" ++ [
    (1,"_5",.other "&(*_6)"),(1,"_12",relaxed),(1,"_4",write "fetch_max" "_5" "_9" "_12"),
    (7,"_21",.other "&(*_22).regular"),(7,"_29",relaxed),(7,"_20",write "fetch_max" "_21" "_26" "_29")])

def seed (t : Table) := writes t (byte 0 "(*_1).state" "_5" "_6" "_4" ++ [
  (0,"_3",.other "&(*(*_1).target)"),(0,"_7",relaxed),(0,"_2",write "fetch_max" "_3" "_4" "_7")])

private def raiseState (x y : String) :=
  Rhs.call "bald_resolve_lazy_table::raise_definition_state" [.move x .other,.move y .other]

def selected (t : Table) := writes t [
  (20,"_38",.use (.constant "const SHARED")),(22,"_39",.use (.bool true)),(23,"_39",.use (.bool false)),
  (25,"_43",.use (.copy "_29" .other)),(27,"_47",.use (.copy "_29" .other))]

theorem typed :
    conditional data_fn_raiseState && shared data_fn_shared &&
    seed Control_bald_resolve_extract_seed_inputs.data_fn_seed &&
    selected Control_bald_resolve_extract_symbols.data_fn_raise &&
    writes data_fn_worker [(1,"_0",.call "bald_resolve_extract_symbols::raise_shared_definitions"
      [.move "_8" .other,.move "_9" .other])] &&
    writes data_fn_localRaise [
      (1,"_5",.other "&(*_6)"),(1,"_9",.use (.copy "_3" .other)),(1,"_4",raiseState "_5" "_9"),
      (7,"_19",.other "&(*_20).regular"),(7,"_18",.other "&(*_19)"),
      (7,"_24",.use (.copy "_3" .other)),(7,"_17",raiseState "_18" "_24")] := by
  decide +kernel

private def raises (p : Program) :=
  p.toList.flatMap fun b => match b with
    | none => []
    | some b => b.ops.filterMap fun
      | .call _ s => if s.startsWith "bald_resolve_extract_symbols::raise_" then some s else none
      | _ => none

private def sharedMode (p : Program) :=
  site p 0 "::raise_with<" && site p 0 ", true>["

def worker : IO Unit := do
  let calls := Control_bald_resolve_extract_speculate.programs.flatMap fun (n,p) =>
    if n.startsWith "bald_resolve_extract_speculate::speculate" then raises p else []
  let [c] := calls | throw (IO.userError "expected one worker publication")
  unless c.startsWith "bald_resolve_extract_symbols::raise_shared_definitions<" do
    throw (IO.userError "wrong publication helper")
  let mode := Control_bald_resolve_extract_symbols.fn_shared
  let some (some b) := mode[0]? | throw (IO.userError "missing worker entry")
  let ops := b.ops.map fun
    | .call p s => Op.call p (s.replace ", true>[" ", false>[")
    | x => x
  unless sharedMode mode && !sharedMode (mode.set! 0 (some { b with ops })) do
    throw (IO.userError "shared mode missing or insensitive to changing the const argument")
  let p := Control_bald_resolve_extract_symbols.fn_raise
  decisions "maximum definition" p 1 (fun b => [(21,arm (b 0) "Real" "*")]) (· 0)
    [(22,"const true",true),(23,"const false",false)] {entry := 21,stop := [24]} [21]
  decisions "worker publication" p 2
    (fun b => [(20,bit (b 0)),(21,arm (b 1) "Real" "*"),(24,bit (b 1))])
    (fun b => b 0 && !b 1)
    [(25,"::raise_definition_shared",true),(27,"::raise_definition<",false)]
    {entry := 20,stop := [29]} [20,24]

def publication : IO Unit := do
  require fn_load [(0,"::Relaxed"),(0,"::load")]
  let kinds : List (Site Nat) := [(2,"::None",0),(3,"::Weak",1),(4,"::Common",2),(5,"::Real",3)]
  for n in [:4] do
    check "load definition" fn_load [[n]] kinds [] {choices := [[(1,if n == 3 then "*" else s!"{n}u8")]]}
  rejectExchange fn_load 1 "0u8" "2u8" [[0]] kinds {entry := 1,choices := [[(1,"0u8")]]}
  sequences "store greater definition" fn_raiseState 1
    (fun b => [(1,bit (b 0))]) (fun b => if b 0 then ["load","store"] else ["load"])
    [(0,"::load","load"),(2,"::store","store")] {} [1]
  for (p,call) in [(fn_localRaise,"::raise_definition_state"),(fn_shared,"::fetch_max")] do
    sequences "optional plain alias" p 1
      (fun b => [(4,arm (b 0) "Some" "*")]) (fun b => if b 0 then ["name","alias"] else ["name"])
      [(1,call,"name"),(7,call,"alias")] {} [4]
  rejectChanges data_fn_raiseState conditional [
    (1,"_6",.binary .lt (.move "_7" .u8) (.move "_10" .u8)),
    (2,"_11",write "store" "_12" "_3" "_16")]
  rejectChanges data_fn_shared shared [
    (1,"_4",write "store" "_5" "_9" "_12"), (7,"_20",write "store" "_21" "_26" "_29")]
  rejectChanges Control_bald_resolve_extract_seed_inputs.data_fn_seed seed [
    (0,"_2",write "store" "_3" "_4" "_7")]
  rejectChanges Control_bald_resolve_extract_symbols.data_fn_raise selected [
    (22,"_39",.use (.bool false)),(23,"_39",.use (.bool true))]

end ArchivePublication

def main : IO Unit := do
  ArchivePublication.worker
  ArchivePublication.publication
  IO.println "Checked worker publication, optional aliases, conditional stores and atomic maxima."
