import Decision
import Operands
import DynOrderMir
import Control_bald_output_reloc_order
import Control_bald_elf_types
import Control_bald_elf_abi

/-! The graph selects a layout and endian flag for the functional key proof.
Keep tests of the compiler's category tags and both key projections here
so a caller change cannot silently invalidate the ordering contract. -/
open Observe Aeneas.Control.Data Relr.Dynamic.Order
open Control_bald_output_reloc_order
namespace OrderKey
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def width (t : Table) (n : Int) := writes t [(0,"_0",.use (.int .usize n))]
private def tag (n : Nat) : Rhs := .construct "bald_output_reloc_order::Category" (some n) []

def fields (t : Table) := writes t [
  (2,"_18",.binary .eq (.move "_19" .usize) (.int .usize 4)),
  (3,"_20",.binary (.shr .panic) (.move "_21" .u64) (.int .i32 8)),
  (3,"_23",.cast .u32 (.move "_24" .u64)),
  (3,"_22",.binary .and (.move "_23" .u32) (.int .u32 255)),
  (4,"_25",.binary (.shr .panic) (.move "_26" .u64) (.int .i32 32)),
  (4,"_27",.cast .u32 (.move "_28" .u64)),
  (9,"_29",tag 3),(14,"_29",tag 2),(17,"_29",tag 0),(18,"_29",tag 1),
  (21,"_46",.use (.copy "_29" .other)),(21,"_47",.use (.copy "_15" .u64)),
  (21,"_48",.use (.copy "_8" .u64)),
  (21,"_0",.construct "()<bald_output_reloc_order::Category, u64, u64>" none
    [.move "_46" .other,.move "_47" .u64,.move "_48" .u64])]

def symbolGuard (t : Table) := writes t [
  (1,"_4",.binary .eq (.move "_5" .u8) (.read "bald_elf_types::STT_GNU_IFUNC" .u8)),
  (2,"_0",.binary .ne (.move "_7" .u16) (.read "bald_elf_types::SHN_UNDEF" .u16))]

def authenticated (t : Table) := writes t [
  (4,"_13",.use (.int .u32 1044)),(5,"_13",.use (.copy "_7" .u32))]

theorem representation :
    width data_fn_width8 4 && width data_fn_width12 4 &&
    width data_fn_width16 8 && width data_fn_width24 8 &&
    fields data_fn_key && symbolGuard data_fn_definedSym && authenticated data_fn_sort &&
    writes Control_bald_elf_types.data_fn_sttIfunc [(0,"_0",.use (.int .u8 10))] &&
    writes Control_bald_elf_types.data_fn_sttFunc [(0,"_0",.use (.int .u8 2))] &&
    writes Control_bald_elf_types.data_fn_undef [(0,"_0",.use (.int .u16 0))] &&
    writes Control_bald_elf_abi.data_fn_symType [(0,"_2",.use (.copy "(*_1).st_info" .u8)),
      (0,"_0",.binary .and (.move "_2" .u8) (.int .u8 15))] := by decide +kernel

def format : IO Unit := do
  require fn_sort [(0,"::r_irelative"),(1,"::r_relative"),(2,"::is_aarch64"),(6,"::reloc_format")]
  decisions "authenticated resolver" fn_sort 1 (fun b => [(3,bit (b 0))])
    (fun b => Mir.authenticated (b 0) 37) [(4,"1044u32",1044),(5,"copy _7",37)] {stop := [6]} [3]
  let layouts := [(8,8,"Rel32"),(10,12,"Rela32"),(12,16,"Rel64"),(14,24,"Rela64")]
  for (_,size,k) in layouts do
    let sites := layouts.map fun (pc,n,_) => (pc,s!" {n}usize, false>",n)
    check k fn_sort [[size]] sites [] {entry := 7,choices := [[(7,k)]]}
  decisions "load width and endian" fn_word 2
    (fun b => [(0,bit (b 0)),(4,bit (b 1)),(14,bit (b 1))])
    (fun b => (b 0,b 1))
    [(5,"::from_be_bytes",(true,true)),(7,"::from_le_bytes",(true,false)),
     (15,"::from_be_bytes",(false,true)),(17,"::from_le_bytes",(false,false))]
    {} [0,4,14]
  rejectChanges data_fn_sort authenticated [(4,"_13",.use (.int .u32 1043))]

def key : IO Unit := do
  require fn_key [(2,"== const 4usize"),(5,".irelative"),(7,".auth_irelative"),
    (10,".lld"),(11,"::get"),(12,"::is_some_and"),(16,".relative")]
  decisions "ELF info" fn_key 1 (fun b => [(2,bit (b 0))])
    (fun b => Mir.parts (if b 0 then 4 else 8) 0x12345678)
    [(3,"const 8i32",(0x123456,0x78)),(4,"const 32i32",(0,0x12345678))] {stop := [5]} [2]
  for defined in [false,true] do
    decisions "resolver type" fn_definedSym 1 (fun b => [(1,bit (b 0))])
      (fun b => Mir.ifunc (if b 0 then 10 else 2) (if defined then 1 else 0))
      [(2,"::SHN_UNDEF",defined),(3,"const false",false)] {} (if defined then [1] else [])
  decisions "category" fn_key 5
    (fun b => [(5,bit (b 0)),(7,bit (b 1)),(10,bit (b 2)),(13,bit (b 3)),(16,bit (b 4))])
    (fun b => Mir.category 0 (if b 4 then 0 else 1) (if b 0 then 0 else 2)
      (if b 1 then 0 else 3) (b 2) (b 3))
    [(9,"::Irelative",3),(14,"::Ifunc",2),(17,"::Relative",0),(18,"::Ordinary",1)]
    {entry := 5} [5,7,10,13,16]
  rejectChanges data_fn_key fields [
    (3,"_20",.binary (.shr .panic) (.move "_21" .u64) (.int .i32 9)),
    (4,"_25",.binary (.shr .panic) (.move "_26" .u64) (.int .i32 31)),(14,"_29",tag 1)]
  rejectChanges data_fn_definedSym symbolGuard [
    (2,"_0",.binary .eq (.move "_7" .u16) (.read "bald_elf_types::SHN_UNDEF" .u16))]

end OrderKey

def main : IO Unit := do
  OrderKey.format
  OrderKey.key
  IO.println "Checked relocation layout dispatch, word order, resolver tests and all category decisions."
