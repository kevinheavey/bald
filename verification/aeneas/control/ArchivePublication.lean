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

private def definition (op : String) (args : List Arg) :=
  Rhs.call ("bald_resolve_lazy_table::{bald_resolve_lazy_table::Definition}::" ++ op) args

def promotion (t : Table) := writes t (byte 0 "_1" "_4" "_5" "_3" ++ [
  (0,"_7",.use (.copy "_3" .u8)),(0,"_8",.use (.copy "_2" .u8)),
  (0,"_6",.binary .gt (.move "_7" .u8) (.move "_8" .u8)),(0,"_9",.use (.copy "_3" .u8)),
  (0,"_0",.call "core::bool::{bool}::then_some" [.move "_6" .bool,.move "_9" .u8])])

def conditional (t : Table) := writes t [
  (0,"_4",.other "&(*_1)"),(0,"_5",relaxed),
  (0,"_3",atomic "load" [.move "_4" .other,.move "_5" .other]),
  (1,"_7",.use (.copy "_2" .other)),(1,"_8",.use (.copy "_3" .u8)),
  (1,"_6",definition "promotion" [.move "_7" .other,.move "_8" .u8]),
  (3,"_9",.use (.copy "(_6 as variant core::option::Option::Some)._0" .u8)),
  (3,"_11",.other "&(*_1)"),(3,"_12",.use (.copy "_9" .u8)),
  (3,"_13",relaxed),(3,"_10",write "store" "_11" "_12" "_13")]

def shared (t : Table) := writes t (
  byte 1 "_3" "_10" "_11" "_9" ++ byte 7 "_3" "_27" "_28" "_26" ++ [
    (1,"_5",.other "&(*_6)"),(1,"_12",relaxed),(1,"_4",write "fetch_max" "_5" "_9" "_12"),
    (7,"_21",.other "&(*_22).regular"),(7,"_29",relaxed),(7,"_20",write "fetch_max" "_21" "_26" "_29")])

def seed (t : Table) := writes t (byte 0 "(*_1).state" "_5" "_6" "_4" ++ [
  (0,"_3",.other "&(*(*_1).target)"),(0,"_7",relaxed),(0,"_2",write "fetch_max" "_3" "_4" "_7")])

private def raiseState (x y : String) :=
  Rhs.call "bald_resolve_lazy_table::raise_definition_state" [.move x .other,.move y .other]

def selected (t : Table) := writes t [
  (18,"_40",.use (.constant "const SHARED")),(20,"_41",.use (.bool true)),(21,"_41",.use (.bool false)),
  (23,"_45",.use (.copy "_29" .other)),(25,"_49",.use (.copy "_29" .other))]

theorem typed :
    writes data_fn_load [(0,"_3",.other "&(*_1)"),(0,"_4",relaxed),
      (0,"_2",atomic "load" [.move "_3" .other,.move "_4" .other]),
      (1,"_0",definition "decode" [.move "_2" .u8])] &&
    promotion data_fn_promotion && conditional data_fn_raiseState && shared data_fn_shared &&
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
  decisions "maximum definition" p 1 (fun b => [(19,arm (b 0) "Real" "*")]) (· 0)
    [(20,"const true",true),(21,"const false",false)] {entry := 19,stop := [22]} [19]
  decisions "worker publication" p 2
    (fun b => [(18,bit (b 0)),(19,arm (b 1) "Real" "*"),(22,bit (b 1))])
    (fun b => b 0 && !b 1)
    [(23,"::raise_definition_shared",true),(25,"::raise_definition<",false)]
    {entry := 18,stop := [27]} [18,22]

def publication : IO Unit := do
  check "decode loaded state" fn_load [[0,1]] [(0,"::load",0),(1,"::decode",1)]
  let kinds : List (Site Nat) := [(1,"::None",0),(2,"::Weak",1),(3,"::Common",2),(4,"::Real",3)]
  for n in [:4] do
    check "load definition" fn_decode [[n]] kinds [] {choices := [[(0,if n == 3 then "*" else s!"{n}u8")]]}
  rejectExchange fn_decode 0 "0u8" "2u8" [[0]] kinds {entry := 0,choices := [[(0,"0u8")]]}
  sequences "store greater definition" fn_raiseState 1
    (fun b => [(2,arm (b 0) "Some" "*")])
    (fun b => if b 0 then ["load","promote","store"] else ["load","promote"])
    [(0,"::load","load"),(1,"::promotion","promote"),(3,"::store","store")] {} [2]
  for (p,call) in [(fn_localRaise,"::raise_definition_state"),(fn_shared,"::fetch_max")] do
    sequences "optional plain alias" p 1
      (fun b => [(4,arm (b 0) "Some" "*")]) (fun b => if b 0 then ["name","alias"] else ["name"])
      [(1,call,"name"),(7,call,"alias")] {} [4]
  rejectChanges data_fn_promotion promotion [
    (0,"_6",.binary .lt (.move "_7" .u8) (.move "_8" .u8)),(0,"_9",.use (.copy "_2" .u8))]
  rejectChanges data_fn_raiseState conditional [
    (1,"_8",.use (.copy "_7" .u8)),(3,"_10",write "store" "_11" "_3" "_13")]
  rejectChanges data_fn_shared shared [
    (1,"_4",write "store" "_5" "_9" "_12"), (7,"_20",write "store" "_21" "_26" "_29")]
  rejectChanges Control_bald_resolve_extract_seed_inputs.data_fn_seed seed [
    (0,"_2",write "store" "_3" "_4" "_7")]
  rejectChanges Control_bald_resolve_extract_symbols.data_fn_raise selected [
    (20,"_41",.use (.bool false)),(21,"_41",.use (.bool true))]

end ArchivePublication

def main : IO Unit := do
  ArchivePublication.worker
  ArchivePublication.publication
  IO.println "Checked worker publication, optional aliases, conditional stores and atomic maxima."
