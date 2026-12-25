import Decision
import Scalar
import DynScratchMir
import Control_bald_output_dyn_tables

/-! File-backed and NOBITS PLT siblings. The size equalities describe successful
arithmetic. The control checks treat lookups, iterator predicates and fallible
calls as inputs and check which writes can follow. -/
open Observe Aeneas.Control.Data Relr.Dynamic.Scratch Control_bald_output_dyn_tables

namespace ScratchPaths
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def sizes (t : Table) (header stride count rel : Nat) (power : Bool) :
    Option (Nat × Nat × Nat) := do
  let e ← Math.run t [("_12",count),("_14.header_size",header),("_14.entry_size",stride),("_40",rel)]
    [(5,["_11","_17","_19","_20","_21","_18","_22","_16"]),
     (if power then (7,["_27","_28","_26","_29","_23"]) else (8,["_23"])),
     (9,["_30","_15","_32","_35","_36","_34","_37","_33","_39"]),(10,["_42","_38"])]
  return (← e.lookup "_32", ← e.lookup "_33", ← e.lookup "_38")

theorem capacities (h s n rel : Nat) (p : Bool) :
    sizes data_fn_scratch h s n rel p = some (Mir.capacities h s n rel p) := by
  cases p <;> rfl

def storage (t : Table) (required size : Nat) (backed : Bool) : Option Nat := do
  let e ← Math.run t [("_76",required),("(*_2[copy _98]).size",size)]
    [(101,["_95"]),(if backed then 102 else 103,["_96"])]
  let some (.call "core::cmp::impls::{impl core::cmp::Ord for u64}::max" [x,y]) :=
    at? t 104 "_94" | none
  let some (.u64,a) := Math.arg e x | none
  let some (.u64,b) := Math.arg e y | none
  return max a b

theorem space (required size : Nat) (b : Bool) :
    storage data_fn_scratch required size b = some (Mir.space required size b) := by
  cases b <;> rfl

theorem sources : writes data_fn_scratch [
    (5,"_14",.use (.copy "_3.sections" .other)),
    (5,"_25",.use (.copy "_3.arch" .other)),
    (5,"_24",.call "bald_elf_types::{bald_elf_types::Arch}::is_ppc64" [.move "_25" .other]),
    (9,"_41",.use (.copy "_3.arch" .other)),
    (9,"_40",.call "bald_elf_types::{bald_elf_types::Arch}::reloc_entry_size" [.move "_41" .other]),
    (10,"_31",.array [.move "_32" .u64,.move "_33" .u64,.move "_38" .u64]),
    (96,"_72",.not (.move "_73" .bool)), (101,"_97",.use (.copy "_72" .bool))] := by
  decide +kernel

def dispatch : IO Unit := do
  require fn_missing [(0,"::is_nobits")]
  require fn_omitted [(0,"::is_nobits")]
  require fn_dispatch [(60,"::any")]
  decisions "scratch diversion" fn_dispatch 2
    (fun b => [(53,arm (b 0) "Some" "*"),(61,bit (b 1))])
    (fun b => Mir.divert (b 0) (b 1))
    [(56,"split_ibt::write",false),(62,"nobits::write",true),(65,"::write_payloads",false)]
    {entry := 53} [53,61]
  require fn_scratch [(1,"::all"),(92,"::find"),(95,"::is_nobits"),
    (99,"::max"),(100,"::unwrap_or"),(104,"::max"),(105,"::try_from")]
  require fn_plt [(0,"::eq")]
  require fn_duplicate [(0,"::eq")]
  require fn_restored [(0,"::eq")]
  decisions "all missing" fn_scratch 1 (fun b => [(2,bit (b 0))]) (fun b => Mir.skip (b 0))
    [(3,"::Ok",true),(4,"::len",false)] {stop := [4]} [2]
  decisions "PowerPC extension" fn_scratch 1 (fun b => [(6,bit (b 0))])
    (fun b => (Mir.capacities 0 0 0 1 (b 0)).1)
    [(7,"const 32u64",32),(8,"const 0u64",0)] {entry := 6,stop := [9]} [6]
  decisions "reuse offset" fn_scratch 1 (fun b => [(93,arm (b 0) "Some" "*")])
    (fun b => Mir.reuse (b 0)) [(94,".offset",true),(95,"::is_nobits",false)]
    {entry := 92,stop := [14,95]} [93]
  decisions "backing size" fn_scratch 1 (fun b => [(101,bit (b 0))])
    (fun b => Mir.space 0 1 (b 0)) [(102,".size",1),(103,"const 0u64",0)]
    {entry := 101,stop := [104]} [101]

def payloads : IO Unit := do
  require fn_scratch [(60,"::is_nobits"),(63,"::any"),(24,"::write_payloads"),
    (36,"::is_nobits"),(39,"::any")]
  sequences "seed payload" fn_scratch 3
    (fun b => [(61,bit (b 0)),(64,bit (b 1)),(71,residual (b 2))])
    (fun b => if Mir.seed (b 0) (b 1) then ["read",if b 2 then "error" else "copy"] else [])
    [(67,".offset","read"),(74,"::copy_from_slice","copy"),(76,"::from_residual","error")]
    {entry := 60,stop := [20,76]} [61,64,71]
  decisions "payload outcome" fn_scratch 1 (fun b => [(26,residual (b 0))])
    (fun b => Mir.resume (b 0)) [(31,"::next",true),(48,"::from_residual",false)]
    {entry := 24,stop := [31,48]} [26]
  sequences "restore payload" fn_scratch 2
    (fun b => [(37,bit (b 0)),(40,bit (b 1))])
    (fun b => if Mir.restore (b 0) (b 1) then ["write"] else [])
    [(46,"::copy_from_slice","write")] {entry := 36,stop := [31]} [37,40]

def splitIbt : IO Unit := do
  require fn_splitWrite [(12,"::is_nobits"),(18,"::is_nobits"),(51,"::is_nobits"),
    (75,"::is_nobits"),(94,"::is_nobits"),(101,"::is_nobits")]
  for (name,start,body,stop,run) in [
      ("initial",13,15,18,Mir.initial), ("header",19,21,43,Mir.header),
      ("bound",52,54,75,Mir.bound), ("tail",76,78,94,Mir.tail),
      ("slot",95,97,101,Mir.slot), ("rel",102,109,111,Mir.rel)] do
    sequences ("split IBT " ++ name) fn_splitWrite 1 (fun b => [(start,bit (b 0))])
      (fun b => if run (b 0) then [true] else [])
      [(body,if name == "rel" then "::put_reloc" else ".offset",true)]
      {entry := start,stop := [stop,48]} [start]

end ScratchPaths

def main : IO Unit := do
  ScratchPaths.dispatch
  ScratchPaths.payloads
  ScratchPaths.splitIbt
  IO.println "Checked PLT scratch sizing, diversion, aliasing, restoration and split IBT writes."
