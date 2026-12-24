import Decision
import Scalar
import HeaderOrder
import HeaderVisibility
import Control_bald_layout_placement
import Control_bald_layout_segments
import Control_bald_layout_unloaded
import Control_bald_output_program_headers
import Control_bald_output_section_headers
import Control_bald_output

/-! Connect the reservation, header and output-allocation contracts to
the typed arithmetic and decisions in the writer and layout pass. -/
open Observe Aeneas.Control.Data Relr.Dynamic.Headers
open Control_bald_layout_segments Control_bald_layout_placement
open Control_bald_layout_assign_sections Control_bald_layout_unloaded
open Control_bald_output_program_headers Control_bald_output_section_headers Control_bald_output

namespace HeaderChecks

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def pad (name : String) (n : Nat) :=
  Rhs.call "core::num::{u64}::next_multiple_of" [.move name .u64,.int .u64 n]

def plan (name : String) :=
  "bald_output_section_headers::{bald_output_section_headers::SectionHeaderPlan<'_0>}::" ++ name

/-- The output is as long as the plan's file size, measured from where the symbol tables start. -/
def allocation (t : Table) := writes t [
  (62,"_161",HeaderOrder.copy64 "(*_12).image.file_data_end"),
  (62,"_160",.call "bald_arithmetic::align_up_pow2" [.move "_161" .u64,.int .u64 8]),
  (68,"_193",.other "&_178"),(68,"_195",HeaderOrder.copy64 "_160"),
  (68,"_197",.other "&(*_12).sections.order"),
  (69,"_192",.call (plan "file_size")
    [.move "_193" .other,.move "_194" .other,.move "_195" .u64,.move "_196" .usize]),
  (70,"_200",HeaderOrder.copy64 "_192"),(70,"_199",.cast .usize (.move "_200" .u64))]

def fileSize (t : Table) := writes t [
  (1,"_0",HeaderOrder.copy64 "_3"),(2,"_6",HeaderOrder.copy64 "(*_1).shoff"),
  (2,"_9",.other "&(*_1)"),(2,"_10",.use (.copy "_4" .usize)),
  (2,"_8",.call (plan "count") [.move "_9" .other,.move "_10" .usize]),
  (3,"_12",.use (.copy "_2" .other)),
  (3,"_11",.call "bald_layout_placement::shdr_size" [.move "_12" .other])]

def rows (t : Table) := writes t [
  (1,"_0",.use (.int .u64 0)),(2,"_6",.use (.copy "_2" .usize)),
  (2,"_5",.cast .u64 (.move "_6" .usize)),(2,"_9",.other "&(*_1).symtab_name"),
  (4,"_7",.use (.int .u64 4)),(5,"_7",.use (.int .u64 2)),
  (6,"_13",.other "&(*_1).symtab_shndx"),
  (7,"_11",.call "core::convert::num::{impl core::convert::From<bool> for u64}::from" [.move "_12" .bool])]

def ext (t : Table) := writes t [
  (0,"_6",HeaderOrder.copy64 "(*_1._0)"),(0,"_5",pad "_6" 4),
  (1,"_8",HeaderOrder.copy64 "(*_1._1)"),
  (1,"_9",.binary (.mul .panic) (.copy "_8" .u64) (.int .u64 4)),
  (1,"_7",.use (.move "_9" .u64)),
  (1,"_0",.construct "bald_output_section_headers::ShndxTable" none
    [.move "_4" .u32,.move "_5" .u64,.move "_7" .u64])]

def names (t : Table) := writes t [
  (3,"_13",.use (.int .u64 0)), (4,"_16",HeaderOrder.copy64 "_9"),
  (5,"_17",.cast .u64 (.move "_18" .usize)),
  (5,"_20",.binary (.add .panic) (.copy "_16" .u64) (.copy "_17" .u64)),
  (5,"_15",.use (.move "_20" .u64)), (5,"_13",pad "_15" 8)]

def extent (t : Table) (shoff num size : Nat) : Option Nat := do
  let e ← Math.run t [("_6",shoff),("_8",num),("_11",size)] [(4,["_13","_7","_14","_0"])]
  e.lookup "_0"

theorem extentEq (shoff n size : Nat) :
    extent data_fn_extent shoff n size = some (shoff + n * size) := by rfl

def sections (t : Table) (n : Nat) (tabs extended : Bool) : Option Nat := do
  let e ← Math.run t [("_5",n),("_11",Relr.Dynamic.Headers.bit extended)]
    [(if tabs then 4 else 5,["_7"]),(6,["_10","_4"]),(8,["_14","_0"])]
  e.lookup "_0"

theorem sectionsEq (n : Nat) (tabs ext : Bool) :
    sections data_fn_count n tabs ext = some (sectionCount n tabs ext) := by
  cases tabs <;> rfl

def extra (t : Table) := writes t [
  (0,"_3",HeaderOrder.copy64 "_1"),
  (0,"_2",.binary (.div .panic) (.move "_3" .u64) (.int .u64 2)),
  (0,"_4",.binary (.shl .panic) (.int .u64 64) (.int .i32 10)),
  (0,"_5",.binary (.add .panic) (.copy "_2" .u64) (.copy "_4" .u64)),
  (0,"_0",.use (.move "_5" .u64))]

def mapped (t : Table) := writes t [
  (0,"_4",.binary .le (.move "_5" .u64) (.move "_6" .u64)),
  (1,"_9",HeaderOrder.copy64 "(*(*_3)).offset"),
  (1,"_10",HeaderOrder.copy64 "(*(*_3)).filesz"),
  (1,"_8",.call "core::num::{u64}::saturating_add" [.move "_9" .u64,.move "_10" .u64]),
  (2,"_0",.binary .le (.move "_7" .u64) (.move "_8" .u64))]

def maximum (t : Table) := writes t [
  (0,"_4",.call "core::convert::num::{impl core::convert::From<u16> for u64}::from"
    [.read "core::num::{u16}::MAX" .u16]),
  (1,"_2",.binary .ge (.move "_3" .u64) (.move "_4" .u64))]

def origin (t : Table) := writes t [
  (17,"_50",.use (.copy "(*_1).abi_version" .u8)),
  (17,"_51",.use (.read "bald_elf_types::EI_ABIVERSION" .usize)),
  (17,"_36[copy _51]",.use (.move "_50" .u8)),
  (20,"_60",.use (.copy "_12" .u16)),(20,"_59",.binary .eq (.move "_60" .u16) (.int .u16 0)),
  (21,"_58",.use (.int .u64 0)),(22,"_58",HeaderOrder.copy64 "_5"),
  (27,"_73",.binary .eq (.move "_74" .u16) (.int .u16 0)),
  (28,"_72",.use (.int .u16 0))] &&
  ((fieldArgs t 44 "_52" "bald_elf_abi::Ehdr").bind (·[5]?)) == some (.move "_58" .u64)

def sizes : IO Unit := do
  unless extra data_fn_room && mapped data_fn_maps && maximum data_fn_validate &&
      origin data_fn_headers && allocation data_fn_write && fileSize data_fn_extent && rows data_fn_count && ext data_fn_shndx && names data_fn_names do
    throw (IO.userError "ELF allocation or header operand changed")
  decisions "extended count" fn_validate 1 (fun b => [(1,Observe.bit (b 0))]) (· 0)
    [(7,"Err",true),(13,"Ok",false)] {} [1]
  decisions "table coverage" fn_maps 1 (fun b => [(0,Observe.bit (b 0))]) (· 0)
    [(1,"::saturating_add",true),(4,"const false",false)] {} [0]
  decisions "table offset" fn_headers 1 (fun b => [(20,Observe.bit (b 0))]) (· 0)
    [(21,"const 0u64",true),(22,"copy _5",false)] {entry := 20, stop := [23]} [20]
  decisions "table stride" fn_headers 1 (fun b => [(27,Observe.bit (b 0))]) (· 0)
    [(28,"const 0u16",true),(29,"::try_from",false)] {entry := 27, stop := [33,35,58]} [27]
  decisions "section header offset" fn_names 1 (fun b => [(2,Observe.bit (b 0))]) (· 0)
    [(3,"const 0u64",true),(5,"::next_multiple_of",false)] {entry := 2, stop := [7]} [2]
  decisions "file extent" fn_extent 1 (fun b => [(0,Observe.bit (b 0))]) (· 0)
    [(1,"copy _3",true),(4,"_0 = move _14",false)] {} [0]
  sequences "section header count" fn_count 2 (fun b => [(0,Observe.bit (b 0)),(3,Observe.bit (b 1))])
    (fun b => if b 0 then [0] else [if b 1 then 4 else 2,3])
    [(1,"const 0u64",0),(4,"const 4u64",4),(5,"const 2u64",2),(8,"_0 = move _14",3)] {} [0,3]
  rejectChanges data_fn_validate maximum [(1,"_2",.binary .gt (.move "_3" .u64) (.move "_4" .u64))]
  rejectChanges data_fn_headers origin [(20,"_59",.binary .ne (.move "_60" .u16) (.int .u16 0))]
  rejectChanges data_fn_write allocation [
    (62,"_160",.call "bald_arithmetic::align_up_pow2" [.move "_161" .u64,.int .u64 4]),
    (68,"_195",HeaderOrder.copy64 "_169")]
  rejectChanges data_fn_extent fileSize [(1,"_0",HeaderOrder.copy64 "(*_1).shoff")]
  rejectChanges data_fn_extent (fun t => extent t 1000 7 64 == some 1448)
    [(4,"_14",.binary (.sub .panic) (.copy "_6" .u64) (.copy "_7" .u64))]
  rejectChanges data_fn_count rows [(5,"_7",.use (.int .u64 3)),(6,"_13",.other "&(*_1).symtab_name")]
  rejectChanges data_fn_shndx ext [(1,"_9",.binary (.mul .panic) (.copy "_8" .u64) (.int .u64 8))]
  rejectChanges data_fn_names names [(5,"_13",pad "_15" 4)]

def visibility : IO Unit := do
  unless site fn_nmagic 0 "Magic::NMagic" && site fn_nonNormal 0 "Magic::NMagic" &&
      site fn_normal 0 "Magic::Normal" && site fn_prepare 361 "::interpreter_section" &&
      site fn_prepare 362 "::filter" && site fn_prepare 364 "::has_phdr_header" &&
      site fn_prepare 390 "::validate_elf_program_header_count" &&
      writes data_fn_filterInterp [(5,"_0",.not (.move "_5" .bool))] &&
      writes data_fn_advertise [(12,"_0",.not (.move "_15" .bool))] do
    throw (IO.userError "unexpected visibility operands")
  rejectChanges data_fn_prepare (fun t => HeaderVisibility.linked t data_fn_filterInterp) [
    (362,"_606",.other "&(*_7.image).headerless"),
    (363,"_609",.other "&_589"),
    (364,"_610",.use (.copy "(*_7.image).headerless" .bool))]
  rejectChanges data_fn_filterInterp (HeaderVisibility.linked data_fn_prepare) [
    (3,"_9",.use (.read "other::{promoted_const}" .other))]
  -- The last arm returns the negation of the NMagic comparison.
  decisions "interpreter" fn_filterInterp 2
    (fun b => [(0,Observe.bit (b 0)),(1,Observe.bit (b 1))])
    (fun b => if !b 0 then 1 else if b 1 then 0 else 2)
    [(7,"const true",1),(2,"const true",0),(3,"::eq",2)] {} [0,1]
  decisions "advertise PHDR" fn_advertise 5
    (fun b => [(0,Observe.bit (b 0)),(1,Observe.bit (b 1)),(3,Observe.bit (b 2)),
               (7,Observe.bit (b 3)),(9,Observe.bit (b 0)),(11,Observe.bit (b 4))])
    (fun b => advertise {lld := b 0,headerless := b 1,nmagic := b 2,interp := b 3,normal := b 4})
    [(5,"const false",false),(8,"const true",true),(12,"~(move _15)",true),(15,"const false",false)]
    {} [0,1,3,7,9,11]

def order (t : Table) := HeaderOrder.groups t true == some (HeaderOrder.order true) &&
  HeaderOrder.groups t false == some (HeaderOrder.order false)

def writer : IO Unit := do
  -- A row function that fails ends the pass before a table exists.
  let ok := [(3,"Continue"),(8,"Continue"),(13,"Continue"),(22,"Continue"),(26,"Continue"),(30,"Continue"),(34,"Continue")]
  sequences "header order" fn_rows 2
    (fun b => ok ++ [(16,Observe.bit (b 0)),(36,Observe.bit (b 0)),(67,Observe.bit (b 1))])
    (fun b => [9,14] ++ (if b 0 then [19] ++ [38,39,41,42,43,44,45,46,47,49,50]
      else [17,19] ++ [52,53,55,56,57,58,60,61,62,63,65]) ++ (if b 1 then [69] else []))
    ([9,14,38,39,41,42,43,46,49,52,55,56,57,58,60,65,69].map (fun pc => (pc,"::push",pc)) ++
      [(17,"::push_riscv",17),(19,"::push_loads",19),(44,"::push_stack",44),(45,"::push_openbsd",45),
       (47,"::push_notes",47),(50,"::push_riscv",50),(53,"::push_notes",53),(61,"::push_stack",61),
       (62,"::push_openbsd",62),(63,"::push_mbind",63)]) {} [16,36,67]
  unless writes data_fn_rows [
      (6,"_12",.other "&mut _2"),
      (16,"_33",.use (.copy "(*_1).lld" .bool)),(36,"_68",.use (.copy "(*_1).lld" .bool)),
      (67,"_155",.use (.copy "(*_1).s390_pgste" .bool)),(68,"_157",.other "&two-phase-mut _2"),
      (68,"_159",.call "bald_output_program_headers::blank"
        [.read "bald_output_program_headers::PT_S390_PGSTE" .u32]),
      (71,"_160",.use (.move "_2" .other))] && site fn_pgste 0 "1879048192u32" do
    throw (IO.userError "invalid program header table or PGSTE")
  rejectChanges data_fn_rows order [
    (9,"_22",.use (.copy "_27" .other)),(39,"_77",.use (.copy "_47" .other)),
    (54,"_122",.call "bald_output_program_headers::relro_row" [.move "_123" .other]),
    (56,"_127",.use (.copy "_54" .other)),
    (17,"_34",.call "bald_output_program_headers::push_notes" [.move "_35" .other,.move "_36" .other])]
  rejectChanges data_fn_prepare (fun t => (HeaderOrder.sumInputs t).isSome) [
    (368,"_651",.use (.copy "_607" .bool)),
    (385,"_705",.binary (.sub .panic) (.copy "_620" .u64) (.copy "_703" .u64))]

end HeaderChecks

def main : IO Unit := do
  HeaderChecks.sizes
  HeaderChecks.visibility
  HeaderChecks.writer
  IO.println "Checked header reservation, both emission orders, visibility and allocation arithmetic."
