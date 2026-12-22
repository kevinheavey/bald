import Decision
import DynFlowMir
import RelaFields

/-! Compose the decision regions around the actual RELA writers. Calls
into other crates are observed with explicit hypotheses on their results.
The record proofs use the values at the boundary of the successful path. -/
open Aeneas.Control.Data Control_bald_output_dyn_tables Control_bald_output_dyn_relocs
open Control_bald_output_dyn_records Observe Relr.Dynamic Relr.Dynamic.Flow

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace WriterFlow

deriving instance Repr for Call

def sec (present : Bool) := arm present "Some" "*"

def pltOffset (offset count : Nat) : Option Nat := do
  let e ← ElfExpr.trace data_fn_pltStart [("(*_15).offset",offset),("_4.plt_symbol_count",count)]
    [(3,[14,20,19,21]),(4,[23,18,13]),(5,[12]),(6,[11])]
  e.lookup "_11"

theorem plt_offset (offset count : Nat) :
    pltOffset offset count = CfgMir.pltStart true false offset count := by rfl

def dispatch : IO Unit := do
  check "advance" fn_put [["range","bytes","copy","advance"]]
    [(8,"::index_mut","range"),(9,"::bytes_of","bytes"),(10,"::copy_from_slice","copy"),
     (11,"24usize","advance")] [] { choices := [[(1,"false")]] }
  sequences "section dispatch" fn_dynamic 5
    (fun b => [(0,sec (b 0)),(3,bit (b 1)),(8,bit (b 2)),(11,residual (b 3)),(15,residual (b 4))])
    (fun b => CfgMir.dispatch (b 0) (b 1) (b 2) (b 3) (b 4))
    [(9,"::write_imports_and_ifuncs",.imports),(13,"::write",.tls),
     (372,"::from_residual",.fail),(360,"::from_residual",.fail)]
    { stop := [18] } [0,3,8,11,15]
  require fn_pltSize [(1,"::is_nobits"), (2,"~(move _5)")]
  require fn_pltStart [(0,"::filter"),(3,"::reloc_entry_size"),(4,"::add"),(5,"::get")]
  sequences "PLT suffix" fn_pltStart 2 (fun b => [(1,sec (b 0 && !b 1))])
    (fun b => (CfgMir.pltStart (b 0) (b 1) 8 4).toList)
    [(6,"::write_impl",104)] {} [1]

def imports : IO Unit := do
  sequences "import lookup" fn_imports 3
    (fun b => [(124,arm (b 0) "Some" "None"),(126,bit (b 1)),(131,bit (b 2))])
    (fun b => match CfgMir.importAction (b 0) (b 1) (b 2) with
      | .skip => [] | .emit => ["emit"] | .error => ["fail"])
    [(149,"::call_mut","emit"),(134,"::call","fail")]
    { entry := 124, stop := [154,135,150] } [124,126,131]
  require fn_imports [(15,"const true"),(16,"const false"),(18,"::address_entry"),(21,"::contains")]
  sequences "explicit addends" fn_imports 4
    (fun b => [(14,arm (b 0) "AddrAt" "*"),(17,bit (b 0)),(19,sec (b 1)),
      (20,arm (b 2) "Global" "*"),(22,bit (b 3))])
    (fun b => if CfgMir.importAt (b 0) (b 1) (b 2) (b 3) then ["emit"] else [])
    [(23,"::call_mut","emit")] { entry := 14, stop := [43,42,41,24] } [17,19,20,22]

def glob (got slot sym a : Nat) :=
  ElfExpr.fields data_fn_glob [("(*(*_1)._0).got_addr",got),("_2.1",slot),("_2.2",a),("_17",sym)]
    [(0,[4,5,11,12,13,10]), (2,[16,15,22]),(3,[21,14,24])] 3 9

theorem glob_fields (got slot sym a : Nat) :
    glob got slot sym a = some (CfgMir.glob got slot sym a) := by rfl

def symbolic (site sym kind a : Nat) :=
  ElfExpr.fields data_fn_dynamic [("_169",site),("_173",sym),("_201",kind),("_172",a)]
    [(267,[207,211,210,209,213,212,208,214])] 267 206

theorem symbolic_fields (site sym kind a : Nat) :
    symbolic site sym kind a = some (CfgMir.symbolic site sym kind a) := by rfl

def sentinels (t : Table) := writes t [
  (236,"_175",.use (.copy "_170" .u32)),
  (236,"_177",.binary (.sub .panic) (.read "core::num::{u32}::MAX" .u32) (.int .u32 1)),
  (236,"_176",.use (.move "_177" .u32)),
  (236,"_174",.binary .eq (.move "_175" .u32) (.move "_176" .u32)),
  (255,"_186",.use (.copy "_170" .u32)),
  (255,"_185",.binary .eq (.move "_186" .u32) (.read "core::num::{u32}::MAX" .u32)),
  (256,"_173",.use (.int .u32 0))]

def lookup : IO Unit := do
  rejectChanges data_fn_dynamic sentinels [
    (236,"_177",.binary (.sub .panic) (.read "core::num::{u32}::MAX" .u32) (.int .u32 2)),
    (256,"_173",.use (.int .u32 1))]
  for id in [0,2^32-3,2^32-2,2^32-1] do
    sequences "symbolic index" fn_dynamic 2
      (fun b => [(236,bit (id == 2^32-2)),(255,bit (id == 2^32-1)),
         (239,residual (!b 0)),(261,residual (!b 1))])
      (fun b => (CfgMir.dynamicIndex id (if b 0 then some 8 else none)
        (if b 1 then some 42 else none)).toList)
      [(240,"::get",8),(256,"const 0u32",0),(262,"::get",42)]
      { entry := 236, stop := [243,284,266] }
      (if id == 2^32-2 then [236,239] else if id == 2^32-1 then [255] else [261])

theorem copy_filters : writes data_fn_primary [
    (0,"_4",.use (.copy "(*(*_3)).duplicate" .bool)), (0,"_0",.not (.move "_4" .bool))] &&
    writes data_fn_aliasCopy [(0,"_0",.use (.copy "(*(*_3)).copy_record" .bool))] &&
    writes data_fn_imports [
      (81,"_114",.use (.copy "(*_112).address" .u64)),
      (81,"_113",.binary .eq (.move "_114" .u64) (.int .u64 0)),
      (61,"_161",.use (.copy "(*_4.copies)[copy _162].address" .u64)),
      (61,"_172",.use (.copy "_161" .u64))] := by decide +kernel

def copies : IO Unit := do
  decisions "discarded COPY storage" fn_imports 1 (fun b => [(81,bit (b 0))])
    (fun b => !b 0) [(89,"Err",false),(103,"::put",true)]
    { entry := 81, stop := [90,104] } [81]
  check "primary copy" fn_imports [["put"]] [(103,"::put","put")] []
    { entry := 100, stop := [52], choices := [[(105,"Continue")]] }
  check "alias copy" fn_imports [["put"]] [(64,"::put","put")] []
    { entry := 60, stop := [58], choices := [[(66,"Continue")]] }

def writers : IO Unit := do
  sequences "IPLT" fn_iplt 6 (fun b => [(0,sec (b 0)),(2,bit (b 1)),(4,sec (b 2)),
      (5,bit (b 3)),(7,bit (b 4)),(12,bit (b 5))])
    (fun b => if CfgMir.iplt (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) then [1] else [])
    [(14,"::eq",1)] { stop := [15] } [0,2,4,5,7,12]
  require fn_inDyn [(0,".in_rela_dyn")]
  sequences "dynamic IFUNC" fn_ifunc 3 (fun b => [(1,bit (b 0)),(4,sec (b 1 && b 2))])
    (fun b => if CfgMir.dyn (b 0) (b 1) (b 2) then [1] else [])
    [(5,"::index",1)] { stop := [6] } [1,4]
  for (ibt,p,pc) in [(false,fn_classic,37),(true,fn_ibt,38)] do
    decisions "PLT addend" p 1 (fun b => [(pc,bit (b 0))])
      (fun b => match CfgMir.plt ibt (b 0) 5 1 3 7 with
        | .jumpMarked .. | .ibtMarked .. => true | _ => false)
      [(pc+1,"cast<i64>",true),(pc+2,"const 0i64",false)]
      { entry := pc, stop := [pc+3] } [pc]
  sequences "init and fini tags" fn_emitTags 5
    (fun b => [(84,sec (b 0)),(89,sec (b 1)),(94,sec (b 2)),(100,sec (b 3)),(106,sec (b 4))])
    (fun b => CfgMir.hooks ⟨if b 0 then some 1 else none,if b 1 then some 2 else none,
      if b 2 then some (3,4) else none,if b 3 then some (5,6) else none,
      if b 4 then some (7,8) else none⟩)
    [(87,"::push",12),(92,"::push",13),(96,"::push",32),(98,"::push",33),
     (102,"::push",25),(104,"::push",27),(108,"::push",26),(110,"::push",28)]
    { entry := 84, stop := [112] } [84,89,94,100,106]

end WriterFlow

def main : IO Unit := do
  WriterFlow.dispatch
  WriterFlow.imports
  WriterFlow.lookup
  WriterFlow.copies
  WriterFlow.writers
  IO.println "Checked relocation dispatch, imports, COPY, symbolic indices, IFUNC, PLT and hooks."
