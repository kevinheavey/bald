import ByteCases
import Decision
import DynMergeRust
import Control_bald_elf_code_fill
import Control_bald_incremental_slots
import Control_bald_layout_bin_chunks
import Control_bald_layout_bin_serial
import Control_bald_layout_bin_order
import Control_bald_layout_script_input_order

/-! Check the layout cursor arithmetic, alignment and padding path,
the GNU sort choices used in DynMerge and the padding table itself. -/
open Observe Observe.Bytes Aeneas.Control.Data Relr.Dynamic.Merge
open Control_bald_elf_code_fill Control_bald_incremental_slots
open Control_bald_layout_bin_chunks Control_bald_layout_bin_serial
open Control_bald_layout_bin_order Control_bald_layout_script_input_order

namespace MergePacking
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def expr (t : Table) (pc : Nat) (id : String) (e : Observe.Math.Env) := do
  Observe.Math.value e (← at? t pc id)

theorem live (size deleted : Nat) :
    expr data_fn_geometry 6 "_21" [("_17",size),("_18",deleted)] =
      some (Rust.bytes size deleted) := by rfl

/-- `assign` replaces each advance with the input's offset and returns the
size of the output section (`OffsetAssign.assign_exact`). A new order stores
both as they are. -/
def offsets (t : Table) := writes t [
  (2,"_6",.call "core::iter::traits::iterator::Iterator::collect" [.move "_7" .other]),
  (3,"_19",.other "&mut _6"),(3,"_18",.other "&mut (*_19)"),
  (4,"_16",.other "&two-phase-mut (*_17) with_metadata(read _17.metadata)"),
  (4,"_15",.call "bald_layout_bin_order::assign" [.move "_16" .other,.move "_20" .other]),
  (7,"_13",.use (.copy "_24" .u64)),(7,"(*_4).size",.use (.move "_13" .u64)),
  (8,"_26",.other "&two-phase-mut (*_3) with_metadata(read _3.metadata)"),
  (8,"_30",.other "&(*_5) with_metadata(read _5.metadata)"),
  (8,"_29",.call "core::slice::{[T]}::iter" [.move "_30" .other]),
  (9,"_31",.other "&_6"),
  (9,"_28",.call "core::iter::traits::iterator::Iterator::zip" [.move "_29" .other,.move "_31" .other]),
  (10,"_27",.call "core::iter::traits::iterator::Iterator::map" [.move "_28" .other,.move "_32" .other]),
  (11,"_25",.call "bald_layout_bin_order::store" [.move "_26" .other,.move "_27" .other])]

/-- Each input is paired with the first number of its pair, which is its offset. -/
def paired (t : Table) := writes t [
  (0,"_3",.use (.move "_2.0" .other)),(0,"_4",.use (.copy "(*_3.0)" .other)),
  (0,"_5",.use (.copy "(*_3.1).0" .u64)),(0,"_6",.use (.copy "_4" .other)),(0,"_7",.use (.copy "_5" .u64)),
  (0,"_0",.construct "()<bald_input_types::InputSectionId, u64>" none [.move "_6" .other,.move "_7" .u64])]

/-- `store` hands each pair to the write (`StoredOffsets.store_exact`). -/
def stored (t : Table) := writes t [
  (8,"_9",.use (.copy "(_6 as variant core::option::Option::Some)._0.0" .other)),
  (8,"_10",.use (.copy "(_6 as variant core::option::Option::Some)._0.1" .u64)),
  (8,"_12",.other "&two-phase-mut (*_1)"),
  (8,"_13",.use (.copy "_9" .other)),(8,"_14",.use (.copy "_10" .u64)),
  (8,"_11",.call "TraitClause0::set_offset"
    [.move "_12" .other,.move "_13" .other,.move "_14" .u64])]

/-- The write goes to the row of the input's file and section. `StoredOffsets.Writes` assumes that. -/
def written (t : Table) := writes t [
  (0,"_4",.use (.copy "_3" .u64)),(0,"_7",.use (.copy "_2" .other)),
  (0,"_6",.call "bald_input_types::{bald_input_types::InputSectionId}::file" [.move "_7" .other]),
  (1,"_5",.call "bald_input_types::{bald_input_types::FileId}::index" [.move "_6" .other]),
  (2,"_11",.use (.copy "_2" .other)),
  (2,"_10",.call "bald_input_types::{bald_input_types::InputSectionId}::section" [.move "_11" .other]),
  (3,"_9",.call "bald_input_types::{bald_input_types::SectionId}::index" [.move "_10" .other]),
  (4,"(*(*_1)[copy _5])[copy _9].offset",.use (.move "_4" .u64))]

/-- The live size is the advance without a slot name, and the closure's
input with one. The alignment is returned unchanged. -/
def geometry (t : Table) := writes t [
  (5,"_9",.use (.copy "_11.0" .u64)),(5,"_10",.use (.copy "_11.1" .u64)),
  (5,"_17",.use (.copy "_9" .u64)),(6,"_16",.use (.move "_21" .u64)),
  (6,"_23",.use (.copy "_4" .other)),(6,"_24",.use (.copy "_16" .u64)),
  (6,"_28",.other "&_16"),
  (6,"_22",.call "core::option::{core::option::Option<T>}::map_or"
    [.move "_23" .other,.move "_24" .u64,.move "_25" .other]),
  (7,"_29",.use (.copy "_22" .u64)),(7,"_30",.use (.copy "_10" .u64)),
  (7,"_0",.construct "()<u64, u64>" none [.move "_29" .u64,.move "_30" .u64])]

def reserved (t : Table) := writes t [
  (2,"_8",.use (.copy "(*_4).sh_type" .u32)),(2,"_9",.use (.copy "(*_4).sh_flags" .u64)),
  (2,"_11",.use (.copy "(*_1._2)" .u64)),
  (2,"_0",.call "bald_layout_bin_order::slot_advance"
    [.move "_8" .u32,.move "_9" .u64,.move "_10" .other,.move "_11" .u64])]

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

theorem operands : offsets data_fn_place && paired data_fn_paired && stored data_fn_store && written data_fn_write &&
    geometry data_fn_geometry &&
    reserved data_fn_reserved && growth data_fn_checked &&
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
  -- The serial caller stores an input with its alignment and advance. StoreInput.lean
  -- proves what the store does. Only a successful one may publish the offset.
  decisions "contribution advance" fn_assign 2
    (fun b => [(102,Observe.bit (b 0)),(104,Observe.bit (b 1))]) (fun b => b 0 && b 1)
    [(105,"::incremental_slot(",true),(108,"_224 = copy _58",false)]
    {entry := 102,stop := [109]} [102,104]
  require fn_assign [(102,"(*(*_1)._10)"),(103,"::incremental_pad_eligible"),
    (105,"_231 = copy _58"),(105,"::incremental_slot(move _231)"),
    (109,"_236 = copy _59"),(109,"_237 = copy _224"),(109,"align: move _236, advance: move _237"),
    (109,"_240 = &two-phase-mut (*_220)"),(109,"_241 = copy _232"),(110,"::store<"),
    -- SerialRows.lean proves that write_row changes the row of this section and no other.
    (112,"_238 = copy _246"),(112,"_255 = copy _50"),(112,"_256 = copy _88"),(112,"_257 = copy _238"),
    (112,"::write_row<"),(112,"(move _254, move _255, move _256, move _257)")]
  sequences "checked contribution" fn_assign 1 (fun b => [(111,arm (b 0) "Err" "Ok")])
    (fun b => if b 0 then [0] else [0,1])
    [(110,"::store<",0),(112,"::write_row<",1)]
    {entry := 110,stop := [114,121]} [111]
  -- SectionAppend.lean proves what append itself does to every section.
  sequences "append" fn_append 1 (fun b => [(9,residual (b 0))]) (fun b => if b 0 then [0] else [0,1])
    [(7,"::place(",0),(10,"(*_1).size = move _25",1)] {} [9]
  sequences "chunk lookup" fn_find 1 (fun b => [(1,arm (b 0) "Some" "*")])
    (fun b => if b 0 then [0,2,3] else [0,6,7])
    [(0,"::parts",0),(2,"::rank_key",2),(3,"::get",3),(6,"::as_slice",6),(7,"::first_match",7)] {} [1]
  sequences "first matching chunk" fn_firstMatch 0 (fun _ => []) (fun _ => [0,1])
    [(0,"::iter",0),(1,"::position",1)]
  sequences "all offsets" fn_assignAll 0 (fun _ => []) (fun _ => [0,1])
    [(0,"bald_arithmetic::offsets::assign",0),(1,"::map_err",1)]
  sequences "new order" fn_place 1 (fun b => [(6,residual (b 0))])
    (fun b => if b 0 then [0] else [0,1,2])
    [(4,"::assign<",0),(7,"(*_4).size = move _13",1),(11,"::store<",2)] {} [6]
  sequences "one input of a new order" fn_store 1 (fun b => [(3,arm (b 0) "Some" "None")])
    (fun b => if b 0 then [0,1] else [0])
    [(2,"::next<",0),(8,"::set_offset",1)] {entry := 2,stop := [9]} [3]
  check "offset of one input" fn_write [[0,1,2,3,4]]
    [(0,"::file(",0),(1,"::index(",1),(2,"::section(",2),(3,"::index(",3),(4,".offset",4)]
  check "section geometry" fn_geometry [[4,5,6,7]]
    [(4,"::section_geometry",4),(5,"::total",5),(6,"panic.-",6),(6,"::map_or",7)]
  check "reserved geometry" fn_reserved [[2]] [(2,"::slot_advance",2)]
  decisions "reserve space" fn_advance 1 (fun b => [(1,Observe.bit (b 0))]) (· 0)
    [(2,"::incremental_slot",true),(4,"copy _4",false)] {} [1]
  rejectChanges data_fn_geometry (fun t =>
    expr t 6 "_21" [("_17",8),("_18",2)] == some (Rust.bytes 8 2) && geometry t)
    [(6,"_21",.binary (.add .panic) (.copy "_17" .u64) (.copy "_18" .u64)),
     (6,"_24",.use (.copy "_9" .u64)),(7,"_30",.use (.copy "_9" .u64))]
  rejectChanges data_fn_reserved reserved [(2,"_11",.use (.copy "(*_1._1)" .u64))]
  rejectChanges data_fn_place offsets
    [(7,"_13",.use (.int .u64 0)),(9,"_31",.other "&_5")]
  rejectChanges data_fn_paired paired [(0,"_5",.use (.copy "(*_3.1).1" .u64))]
  rejectChanges data_fn_store stored [(8,"_14",.use (.copy "_9" .u64))]
  rejectChanges data_fn_write written
    [(2,"_11",.use (.copy "_7" .other)),
     (4,"(*(*_1)[copy _5])[copy _9].offset",.use (.int .u64 0))]
  rejectChanges data_fn_checked growth
    [(2,"_8",.binary (.sub .panic) (.copy "_7" .u64) (.int .u64 31)),
     (4,"_15",.binary (.add .panic) (.copy "_10" .u64) (.int .u64 47))]
  IO.println "Section ordering, padding, deletion, placement and cursor advance checked"

end MergePacking

def main := MergePacking.verify
