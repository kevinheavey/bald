import Decision
import Operands
import DynWireMir
import Control_bald_output_dyn_records
import Control_bald_output_plt
import Control_bald_elf_abi
import Control_bald_elf_types

/-! Surround the two proved TryFrom functions with the writer's actual
dispatch, copy and cursor updates. The mapped address and successful
slice indexing are inputs to this check. -/
open Observe Aeneas.Control.Data Relr.Dynamic.Wire
open Control_bald_output_dyn_records Control_bald_output_plt
open Control_bald_elf_abi Control_bald_elf_types

namespace RecordSink

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def size (n : Int) := Arg.int .usize n
def inc (src : String) (n : Int) := Rhs.binary (.add .panic) (.copy src .usize) (size n)

def frame (t : Table) (pc : Nat) (dest : String) (n : Int) :=
  writes t [
    (pc,dest,.construct "core::ops::range::RangeTo<usize>" none [size n]),
    (pc+3,"_0",.construct "core::result::Result<usize, bald_elf_abi::Elf32RangeError>"
      (some 0) [size n])]

def cursor (t : Table) := writes t [
  (4,"_32",.use (.copy "(*_4)" .usize)),(4,"_34",.use (.copy "(*_4)" .usize)),
  (4,"_35",inc "_34" 12),(4,"_33",.use (.move "_35" .usize)),
  (4,"_31",.construct "core::ops::range::Range<usize>" none [.move "_32" .usize,.move "_33" .usize]),
  (5,"_26",.call "bald_elf_abi::put_reloc32" [.move "_27" .other,.move "_36" .other,.bool true]),
  (8,"_41",.binary (.add .panic) (.copy "(*_4)" .usize) (.copy "_24" .usize)),
  (8,"(*_4)",.use (.move "_41" .usize)),
  (14,"_57",inc "_56" 8),(17,"_62",inc "(*_4)" 8),
  (17,"(*_4)",.use (.move "_62" .usize)),
  (43,"_16",inc "_15" 24),(46,"_21",inc "(*_4)" 24),
  (46,"(*_4)",.use (.move "_21" .usize))]

def late (t : Table) := writes t [
  (17,"_64",.use (.copy "_5.r_addend" .i64)),
  (17,"_63",.binary .ne (.move "_64" .i64) (.int .i64 0)),
  (22,"_68",.binary .eq (.move "_69" .u32) (.read "bald_elf_types::R_386_PC32" .u32)),
  (25,"_75",.use (.copy "_5.r_offset" .u64)),
  (30,"_81",.binary .eq (.move "_85" .u32) (.read "bald_elf_types::R_386_TLS_DESC" .u32)),
  (31,"_81",.use (.bool false)),(33,"_87",.binary (.mul .panic) (size 4) (.copy "_80" .usize)),
  (33,"_88",.binary (.add .panic) (.copy "_78" .usize) (.copy "_79" .usize)),
  (33,"_92",.other "&_77"),(33,"_93",.other "&_5")]

def delayedWord (t : Table) := writes t [
  (0,"_6",.use (.copy "(*_1._0)" .usize)),(0,"_8",.use (.copy "(*_1._1).r_addend" .i64)),
  (0,"_7",.cast .u32 (.move "_8" .i64)),
  (0,"_5",.construct "()<usize, u32>" none [.move "_6" .usize,.move "_7" .u32])]

def patch (t : Table) := writes t [
  (11,"_18",inc "_17" 4),(12,"_15",.binary .le (.move "_16" .usize) (.move "_19" .usize)),
  (15,"_21",.call "bald_elf_byteorder::write"
    [.move "_22" .other,.move "_23" .usize,size 4,.move "_24" .bool,.move "_26" .u64])]

theorem widths : frame data_fn_narrow 4 "_16" 12 && frame data_fn_narrow 13 "_32" 8 &&
    cursor data_fn_writeRel && late data_fn_writeRel && delayedWord data_fn_mapped &&
    patch data_fn_storeRel &&
    writes data_fn_pc32 [(0,"_0",.use (.int .u32 2))] &&
    writes data_fn_tlsDesc [(0,"_0",.use (.int .u32 41))] := by decide +kernel

def checkSink : IO Unit := do
  decisions "record dispatch" fn_put 1 (fun b => [(1,Observe.bit (b 0))]) (· 0)
    [(2,"::put_reloc",true),(10,"::copy_from_slice",false)] {} [1]
  sequences "ELF32 record" fn_narrow 2
    (fun b => [(0,Observe.bit (b 0)),(3,residual (b 1)),(12,residual (b 1))])
    (fun b => if b 0 then if b 1 then [1,8] else [1,5,6,7]
      else if b 1 then [10,18] else [10,14,15,16])
    [(1,"::try_from",1),(5,"::bytes_of",5),(6,"::copy_from_slice",6),(7,"12usize",7),
     (8,"::from_residual",8),(10,"::try_from",10),(14,"::bytes_of",14),
     (15,"::copy_from_slice",15),(16,"8usize",16),(18,"::from_residual",18)] {} [0,3,12]
  sequences "record and cursor" fn_writeRel 3
    (fun b => [(1,Observe.bit (b 0)),(3,Observe.bit (b 1)),(7,residual (b 2)),(13,residual (b 2))])
    (fun b => if !b 0 then [44,45,46] else if b 1 then if b 2 then [5,9] else [5,8]
      else if b 2 then [11,40] else [11,15,16,17])
    [(5,"::put_reloc32",5),(8,"(*_4) =",8),(9,"::from_residual",9),
     (11,"::try_from",11),(15,"::bytes_of",15),(16,"::copy_from_slice",16),
     (17,"(*_4) =",17),(40,"::from_residual",40),(44,"::bytes_of",44),
     (45,"::copy_from_slice",45),(46,"(*_4) =",46)] {stop := [18,19]} [1,3,7,13]
  for p in [fn_x86a,fn_x86b] do require p [(0,"::Arch::X86")]
  require fn_writeRel [(0,"::is_32bit"),(2,"::uses_rela"),(21,"::rtype"),(29,"::rtype")]
  -- Nonzero, i386, PC32, queue present, mapped. The descriptor case
  -- changes the destination arithmetically inside bb33.
  sequences "implicit addend" fn_writeRel 5
    (fun b => [(17,Observe.bit (b 0)),(20,Observe.bit (b 1)),(22,Observe.bit (b 2)),
      (24,arm (b 3) "Some" "*"),(26,arm (b 4) "Some" "*"),(28,Observe.bit (b 1))])
    (fun b => if (b 0 || b 1 && b 2) && b 3 then
      if b 4 then if b 1 then [25,30,33] else [25,31,33] else [25] else [])
    [(25,"::addr_to_offset",25),(30,"R_386_TLS_DESC",30),(31,"const false",31),(33,"::with",33)]
    {entry := 17} [17,20,22,24,26,28]
  require fn_mapped [(0,"::push")]
  require fn_applyAddends [(0,"::apply_noting")]
  sequences "bounded addend patch" fn_storeRel 1 (fun b => [(12,Observe.bit (b 0))])
    (fun b => if b 0 then [13,15,16] else [])
    [(13,"::big_endian",13),(15,"::write",15),(16,"::call_mut",16)]
    {entry := 11,stop := [19]} [12]
  rejectChanges data_fn_narrow (fun t => frame t 4 "_16" 12 && frame t 13 "_32" 8)
    [(7,"_0",.use (size 8)),(13,"_32",.construct "core::ops::range::RangeTo<usize>" none [size 12])]
  rejectChanges data_fn_writeRel cursor [(4,"_35",inc "_34" 8),(17,"_62",inc "(*_4)" 12),(46,"_21",inc "(*_4)" 8)]
  rejectChanges data_fn_writeRel late [(17,"_63",.binary .eq (.move "_64" .i64) (.int .i64 0)),
    (33,"_87",.binary (.mul .panic) (size 8) (.copy "_80" .usize))]
  rejectChanges data_fn_mapped delayedWord [(0,"_7",.cast .u64 (.move "_8" .i64))]
  rejectChanges data_fn_storeRel patch [(11,"_18",inc "_17" 8)]
  IO.println "REL and RELA dispatch, copy order, cursor and delayed stores checked"

end RecordSink

def main := RecordSink.checkSink
