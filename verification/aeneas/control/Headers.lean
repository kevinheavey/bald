import Decision
import Scalar
import HeaderOrder
import HeaderVisibility
import Control_bald_layout_placement
import Control_bald_layout_segments
import Control_bald_layout_unloaded
import Control_bald_output_tail
import Control_bald_output

/-! Connect the reservation, header and output-allocation contracts to
the typed arithmetic and decisions in the writer and layout pass. -/
open Observe Aeneas.Control.Data Relr.Dynamic.Headers
open Control_bald_layout_segments Control_bald_layout_placement
open Control_bald_layout_assign_sections Control_bald_layout_unloaded
open Control_bald_output_patch Control_bald_output_tail Control_bald_output

namespace HeaderChecks

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def pad (name : String) (n : Nat) :=
  Rhs.call "core::num::{u64}::next_multiple_of" [.move name .u64,.int .u64 n]

def allocation (t : Table) := writes t [
  (62,"_160",HeaderOrder.copy64 "(*_12).image.file_data_end"),
  (62,"_159",.call "bald_arithmetic::align_up_pow2" [.move "_160" .u64,.int .u64 8]),
  (67,"_187",.use (.int .u64 0)), (70,"_193",.use (.int .u64 4)),
  (71,"_193",.use (.int .u64 2)), (76,"_200",HeaderOrder.copy64 "_159"),
  (77,"_202",HeaderOrder.copy64 "_185"),(77,"_204",HeaderOrder.copy64 "_187")]

def ext (t : Table) := writes t [
  (0,"_6",HeaderOrder.copy64 "(*_1._0)"),(0,"_5",pad "_6" 4),
  (1,"_8",HeaderOrder.copy64 "(*_1._1)"),
  (1,"_9",.binary (.mul .panic) (.copy "_8" .u64) (.int .u64 4)),
  (1,"_7",.use (.move "_9" .u64)),
  (1,"_0",.construct "bald_output_tail::ShndxTable" none
    [.move "_4" .u32,.move "_5" .u64,.move "_7" .u64])]

def names (t : Table) := writes t [
  (3,"_13",.use (.int .u64 0)), (4,"_16",HeaderOrder.copy64 "_9"),
  (5,"_17",.cast .u64 (.move "_18" .usize)),
  (5,"_20",.binary (.add .panic) (.copy "_16" .u64) (.copy "_17" .u64)),
  (5,"_15",.use (.move "_20" .u64)), (5,"_13",pad "_15" 8)]

def extent (t : Table) (shoff num size : Nat) : Option Nat := do
  let e ← Math.run t [("_185",shoff),("_187",num),("_205",size)]
    [(77,["_202","_204"]),(78,["_207","_203","_208","_200"])]
  e.lookup "_200"

theorem extentEq (shoff n size : Nat) :
    extent data_fn_write shoff n size = some (shoff + n * size) := by rfl

def sections (t : Table) (n : Nat) (tabs extended : Bool) : Option Nat := do
  let e ← Math.run t [("_191",n),("_196",Relr.Dynamic.Headers.bit extended)]
    [(69,["_190"]),(if tabs then 70 else 71,["_193"]),
     (72,["_195","_189"]),(74,["_199","_187"])]
  e.lookup "_187"

theorem sectionsEq (n : Nat) (tabs ext : Bool) :
    sections data_fn_write n tabs ext = some (sectionCount n tabs ext) := by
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
  (17,"_52",.use (.copy "_3.abi_version" .u8)),
  (17,"_53",.use (.read "bald_elf_types::EI_ABIVERSION" .usize)),
  (17,"_38[copy _53]",.use (.move "_52" .u8)),
  (20,"_62",.use (.copy "_14" .u16)),(20,"_61",.binary .eq (.move "_62" .u16) (.int .u16 0)),
  (21,"_60",.use (.int .u64 0)),(22,"_60",HeaderOrder.copy64 "_7"),
  (27,"_75",.binary .eq (.move "_76" .u16) (.int .u16 0)),
  (28,"_74",.use (.int .u16 0))] &&
  ((fieldArgs t 44 "_54" "bald_elf_abi::Ehdr").bind (·[5]?)) == some (.move "_60" .u64)

def sizes : IO Unit := do
  unless extra data_fn_room && mapped data_fn_maps && maximum data_fn_validate &&
      origin data_fn_headers && allocation data_fn_write && ext data_fn_shndx && names data_fn_names do
    throw (IO.userError "ELF allocation or header operand changed")
  decisions "extended count" fn_validate 1 (fun b => [(1,Observe.bit (b 0))]) (· 0)
    [(7,"Err",true),(13,"Ok",false)] {} [1]
  decisions "table coverage" fn_maps 1 (fun b => [(0,Observe.bit (b 0))]) (· 0)
    [(1,"::saturating_add",true),(4,"const false",false)] {} [0]
  decisions "table offset" fn_headers 1 (fun b => [(20,Observe.bit (b 0))]) (· 0)
    [(21,"const 0u64",true),(22,"copy _7",false)] {entry := 20, stop := [23]} [20]
  decisions "table stride" fn_headers 1 (fun b => [(27,Observe.bit (b 0))]) (· 0)
    [(28,"const 0u16",true),(29,"::try_from",false)] {entry := 27, stop := [33,397]} [27]
  decisions "section header offset" fn_names 1 (fun b => [(2,Observe.bit (b 0))]) (· 0)
    [(3,"const 0u64",true),(5,"::next_multiple_of",false)] {entry := 2, stop := [7]} [2]
  sequences "allocation extent" fn_write 2 (fun b =>
      [(66,Observe.bit (b 0)),(69,Observe.bit (b 1)),(75,Observe.bit (b 0))])
    (fun b => if b 0 then [0,1] else [if b 1 then 4 else 2,3,5])
    [(67,"const 0u64",0),(70,"const 4u64",4),(71,"const 2u64",2),
     (72,"::has_symtab_shndx",3),(76,"copy _159",1),(77,"::shdr_size",5)]
    {entry := 66, stop := [79]} [66,69,75]
  rejectChanges data_fn_validate maximum [(1,"_2",.binary .gt (.move "_3" .u64) (.move "_4" .u64))]
  rejectChanges data_fn_headers origin [(20,"_61",.binary .ne (.move "_62" .u16) (.int .u16 0))]
  rejectChanges data_fn_write allocation [
    (62,"_159",.call "bald_arithmetic::align_up_pow2" [.move "_160" .u64,.int .u64 4])]
  rejectChanges data_fn_shndx ext [(1,"_9",.binary (.mul .panic) (.copy "_8" .u64) (.int .u64 8))]
  rejectChanges data_fn_names names [(5,"_13",pad "_15" 4)]

def visibility : IO Unit := do
  unless site fn_nmagic 0 "Magic::NMagic" && site fn_nonNormal 0 "Magic::NMagic" &&
      site fn_normal 0 "Magic::Normal" && site fn_prepare 348 "::interpreter_section" &&
      site fn_prepare 349 "::filter" && site fn_prepare 351 "::has_phdr_header" &&
      site fn_prepare 377 "::validate_elf_program_header_count" &&
      writes data_fn_filterInterp [(5,"_0",.not (.move "_5" .bool))] &&
      writes data_fn_advertise [(12,"_0",.not (.move "_15" .bool))] do
    throw (IO.userError "unexpected visibility operands")
  rejectChanges data_fn_prepare (fun t => HeaderVisibility.linked t data_fn_filterInterp) [
    (349,"_581",.other "&(*_7.image).headerless"),
    (350,"_584",.other "&_564"),
    (351,"_585",.use (.copy "(*_7.image).headerless" .bool))]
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
  decisions "RISC-V insertion" fn_lead 2
    (fun b => [(0,if b 0 then "6u32" else if b 1 then "3u32" else "*")])
    (fun b => b 0 || b 1) [(1,"const true",true),(2,"const false",false)]
  sequences "header order" fn_headers 2
    (fun b => [(175,Observe.bit (b 0)),(220,Observe.bit (b 1))])
    (fun b => (if b 0 then [0,1,2] else [3,4,5,6,7,8,9]) ++ (if b 1 then [10] else []))
    [(180,"::extend",0),(186,"::extend",1),(189,"::extend",2),
     (201,"::take_while",3),(202,"::count",4),(203,"::splice",5),(209,"::extend",6),
     (215,"::extend",7),(217,"::extend",8),(218,"::extend",9),(222,"::push",10)]
    {entry := 175, stop := [224]} [175,220]
  unless writes data_fn_headers [
      (175,"_290",.use (.copy "_3.lld" .bool)),
      (203,"_329",.use (.copy "_319" .usize)),(203,"_330",.use (.copy "_319" .usize)),
      (203,"_331",.use (.move "_267" .other)),(220,"_362",.use (.copy "_3.s390_pgste" .bool))] &&
      site fn_headers 216 "bald_layout_mbind::segments" && site fn_headers 222 "1879048192u32" do
    throw (IO.userError "invalid GNU header insertion or PGSTE")
  rejectChanges data_fn_headers order [
    (176,"_297",.use (.copy "_193" .other)),(177,"_298",.use (.copy "_256" .other)),
    (206,"_339",.use (.copy "_256" .other)),(207,"_340",.use (.move "_232" .other))]
  rejectChanges data_fn_prepare (fun t => (HeaderOrder.sumInputs t).isSome) [
    (355,"_626",.use (.copy "_582" .bool)),
    (372,"_680",.binary (.sub .panic) (.copy "_595" .u64) (.copy "_678" .u64))]

end HeaderChecks

def main : IO Unit := do
  HeaderChecks.sizes
  HeaderChecks.visibility
  HeaderChecks.writer
  IO.println "Checked header reservation, both emission orders, visibility and allocation arithmetic."
