import ByteCases
import Decision
import DynMergeRust
import Control_bald_elf_code_fill
import Control_bald_incremental_slots
import Control_bald_layout_bin_chunks
import Control_bald_layout_bin_core
import Control_bald_layout_bin_order
import Control_bald_layout_script_input_order

/-! Check the layout cursor arithmetic, alignment and padding path,
the GNU sort choices used in DynMerge and the padding table itself. -/
open Observe Observe.Bytes Aeneas.Control.Data Relr.Dynamic.Merge
open Control_bald_elf_code_fill Control_bald_incremental_slots
open Control_bald_layout_bin_chunks Control_bald_layout_bin_core
open Control_bald_layout_bin_order Control_bald_layout_script_input_order

namespace MergePacking
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def expr (t : Table) (pc : Nat) (id : String) (e : Observe.Math.Env) := do
  Observe.Math.value e (← at? t pc id)

theorem live (size deleted : Nat) :
    expr data_fn_place 14 "_30" [("_26",size),("_27",deleted)] =
      some (Rust.bytes size deleted) := by rfl

theorem endOffset (start reserved : Nat) :
    expr data_fn_place 25 "_52" [("_6",start),("_42",reserved)] =
      some (Rust.advance start reserved) := by rfl

def offsets (t : Table) := writes t [
  (13,"_18",.use (.copy "_20.0" .u64)),(13,"_19",.use (.copy "_20.1" .u64)),
  (13,"_26",.use (.copy "_18" .u64)),
  (14,"_25",.use (.move "_30" .u64)),(14,"_32",.use (.copy "_6" .u64)),
  (14,"_33",.use (.copy "_19" .u64)),(15,"_6",.use (.move "_31" .u64)),
  (15,"_34",.use (.copy "_6" .u64)),
  (19,"(*(*_3)[copy _35])[copy _39].offset",.use (.move "_34" .u64)),
  (20,"_42",.use (.copy "_25" .u64)),(23,"_51",.use (.copy "_25" .u64)),
  (25,"_6",.use (.move "_52" .u64))]

def growth (t : Table) := writes t [
  (2,"_8",.binary (.sub .panic) (.copy "_7" .u64) (.int .u64 32)),
  (4,"_15",.binary (.add .panic) (.copy "_10" .u64) (.int .u64 48))]

def nopRows : List Table := [data_fn_nop1,data_fn_nop2,data_fn_nop3,data_fn_nop4,
  data_fn_nop5,data_fn_nop6,data_fn_nop7,data_fn_nop8,data_fn_nop9,data_fn_nop10]

def nops (t : Table) : Option (List Bytes) := do
  let .array args ← at? t 0 "_0" | none
  guard (args.length == nopRows.length)
  nopRows.zipIdx.mapM fun (row,i) => do
    let id := s!"_{3*i+1}"
    let ref := s!"_{3*i+2}"
    let last := s!"_{3*i+3}"
    let src := s!"_{40-i}"
    let key := if i == 9 then "promoted_const" else s!"promoted_const#{9-i}"
    guard (args[i]? == some (.move id .other) &&
      writes t [(0,src,.use (.read ("bald_elf_code_fill::code_fill_for::NOPS::{" ++ key ++ "}") .other)),
        (0,last,.other s!"&(*{src})"), (0,ref,.other s!"&(*{last})")])
    let .other cast ← at? t 0 id | none
    guard (cast.endsWith s!", {i+1}usize>(move {ref})")
    let bs ← arrayAt row 0
    guard (bs.length == i+1)
    return bs

theorem operands : offsets data_fn_place && growth data_fn_checked &&
    nops data_fn_nops == some Rust.nops := by decide +kernel

def compareOrder : IO Unit := do
  let sites := [(1,"::Equal",1),(2,"const false",2),(4,"::call",4),
    (8,"const false",8),(9,"::then_with",9),(11,"::call",11),(12,"::then_with",12),
    (14,"const true",14)]
  for (kind,calls) in [("None",[1]),("ByName",[2]),("ByAlignment",[4]),
      ("ByNameThenAlignment",[8,9]),("ByAlignmentThenName",[11,12]),("ByNameReverse",[14])] do
    check kind fn_compare [calls] sites [] {choices := [[(0,kind)]]}
  rejectExchange fn_compare 0 "ByName" "ByNameReverse" [[2]] sites {choices := [[(0,"ByName")]]}
  rejectExchange fn_compare 0 "ByNameThenAlignment" "ByAlignmentThenName" [[8,9]]
    sites {choices := [[(0,"ByNameThenAlignment")]]}
  decisions "name comparison direction" fn_cmp19 1 (fun b => [(0,Observe.bit (b 0))]) (· 0)
    [(1,"::cmp",true),(3,"::cmp",false)] {} [0]
  require fn_cmp16 [(0,"::cmp")]
  require fn_cmp25 [(0,"const false")]

def verify : IO Unit := do
  compareOrder
  decisions "serial binning" fn_bin 1 (fun b => [(1,Observe.bit (b 0))]) (· 0)
    [(2,"::bin_impl",true),(4,"::bin_impl",false)] {} [1]
  -- The serial caller passes the old size, alignment and advance in order.
  -- Only a successful step may publish the offset and new section size.
  require fn_binImpl [(571,"_675 = copy _644"),(572,"_689 = copy (*_612).size"),
    (572,"_690 = copy _668"),(572,"_691 = copy _675"),
    (572,"::place(move _689, move _690, move _691)"),
    (576,"_683 = copy _685.0"),(576,"_684 = copy _685.1"),
    (578,"_698 = copy _683"),(578,"offset: move _698"),(578,"_700 = copy _684")]
  sequences "checked contribution" fn_binImpl 1 (fun b => [(575,residual (b 0))])
    (fun b => if b 0 then [0] else [0,1,2])
    [(572,"::place(",0),(577,"::into<",1),(578,"(*_612).size = move _700",2)]
    {entry := 571,stop := [578,586]} [575]
  sequences "chunk lookup" fn_find 1 (fun b => [(1,arm (b 0) "Some" "*")])
    (fun b => if b 0 then [0,2,3] else [0,7,8])
    [(0,"::parts",0),(2,"::rank_key",2),(3,"::get",3),(7,"::iter",7),(8,"::position",8)] {} [1]
  sequences "one packed section" fn_place 1 (fun b => [(19,arm (b 0) "Some" "None")])
    (fun b => if b 0 then [12,13,14,19,23,25] else [12,13,14,19,25])
    [(12,"::section_geometry",12),(13,"::total",13),(14,"::align_up_pow2",14),
     (19,".offset",19),(23,"::slot_advance",23),(25,"panic.+",25)]
    {entry := 8,stop := [2]} [19]
  decisions "reserve space" fn_advance 1 (fun b => [(1,Observe.bit (b 0))]) (· 0)
    [(2,"::incremental_slot",true),(4,"copy _4",false)] {} [1]
  rejectChanges data_fn_place (fun t =>
    expr t 14 "_30" [("_26",8),("_27",2)] == some (Rust.bytes 8 2) &&
    expr t 25 "_52" [("_6",16),("_42",8)] == some (Rust.advance 16 8))
    [(14,"_30",.binary (.add .panic) (.copy "_26" .u64) (.copy "_27" .u64)),
     (25,"_52",.binary (.sub .panic) (.copy "_6" .u64) (.copy "_42" .u64))]
  rejectChanges data_fn_checked growth
    [(2,"_8",.binary (.sub .panic) (.copy "_7" .u64) (.int .u64 31)),
     (4,"_15",.binary (.add .panic) (.copy "_10" .u64) (.int .u64 47))]
  IO.println "Section ordering, padding, deletion, placement and cursor advance checked"

end MergePacking

def main := MergePacking.verify
