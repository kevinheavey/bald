import Decision
import Operands
import Control_bald_elf_abi
import Control_bald_elf_byteorder
import Control_bald_output_dyn

/-! Bind the host record layouts and the byte-order pass to one set
of field widths. For these three formats every field is the same size. -/
open Observe Aeneas.Control.Data
open Control_bald_elf_abi Control_bald_elf_byteorder Control_bald_output_dyn

namespace SwapChecks

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def packed (l : Layout) (n : Nat) (rela : Bool) : Bool :=
  l.alignment == 1 && l.size == (if rela then 3 else 2) * n &&
  l.fields == ([("r_offset",0),("r_info",n)] ++ if rela then [("r_addend",2*n)] else [])

def table (t : Table) (base : String) (n : Int) :=
  writes t [
    (0,"_28",.use (.read (base ++ "::{promoted_const#3}") .other)),
    (0,"_15",.other "&(*_28)"), (0,"_14",.other "&(*_15)"),
    (0,"_27",.use (.read (base ++ "::{promoted_const#2}") .other)),
    (0,"_18",.other "&(*_27)"), (0,"_17",.other "&(*_18)"),
    (0,"_0",.construct "bald_elf_byteorder::Class" none
      [.move "_1" .other,.move "_4" .other,.move "_7" .other,.move "_10" .other,
       .move "_13" .other,.move "_16" .other,.move "_19" .other,.move "_22" .other,.int .usize n])]

def order (t : Table) := writes t [
  (4,"_12",.use (.copy "(*_9).rela" .other)), (5,"_15",.use (.copy "(*_9).rel" .other)),
  (5,"_12",.other "&(*_15) with_metadata(read _15.metadata)"),
  (16,"_87",.use (.copy "(*_5).rela_plt_sec" .other)),
  (16,"_93",.other "&(*_12) with_metadata(read _12.metadata)"),
  (18,"_99",.use (.copy "(*_5).rela_dyn_sec" .other)),
  (18,"_105",.other "&(*_12) with_metadata(read _12.metadata)")]

def whole (t : Table) := writes t [
  (4,"_9",.binary (.rem .panic) (.move "_10" .usize) (.move "_12" .usize)),
  (4,"_14",.binary (.sub .panic) (.copy "_7" .usize) (.copy "_9" .usize)),
  (4,"_18",.construct "core::ops::range::RangeTo<usize>" none [.move "_19" .usize]),
  (9,"_35",.use (.copy "(*_24)" .u8))]

theorem formats : packed layout_Rel32 4 false && packed layout_Rela32 4 true &&
    packed layout_Rela 8 true && table data_fn_small "bald_elf_byteorder::ELF32" 4 &&
    table data_fn_wide "bald_elf_byteorder::ELF64" 8 && order data_fn_swap &&
    whole data_fn_records := by decide +kernel

def verify : IO Unit := do
  require fn_cSmall [(0,"::ELF32")]
  require fn_cWide [(0,"::ELF64")]
  decisions "byte order class" fn_classOf 1 (fun b => [(0,Observe.bit (b 0))]) (· 0)
    [(1,"::{promoted_const}",true),(2,"::{promoted_const#1}",false)] {} [0]
  require fn_rel32 [(0,"[const 4u8; 2usize]")]
  require fn_rela32 [(0,"[const 4u8; 3usize]")]
  require fn_rel64 [(0,"[const 8u8; 2usize]")]
  require fn_rela64 [(0,"[const 8u8; 3usize]")]
  for p in [fn_small,fn_wide] do require p [(0,"2usize>(move _14)"),(0,"3usize>(move _17)")]
  require fn_swap [(0,"::is_32bit"),(1,"::of"),(2,"::uses_rela")]
  decisions "byte order fields" fn_swap 1 (fun b => [(3,Observe.bit (b 0))]) (· 0)
    [(4,".rela",true),(5,".rel",false)] {stop := [6]} [3]
  sequences "ordinary versus packed relocation sections" fn_swap 1
    (fun b => [(17,Observe.bit (b 0))]) (fun b => if b 0 then [16,18] else [16])
    [(16,"::swap_tables::{closure#8}",16),(18,"::swap_tables::{closure#9}",18)]
    {entry := 16, stop := [21]} [17]
  require fn_plt [(0,"::swap_records")]
  require fn_dyn [(0,"::swap_records")]
  require fn_uniform [(0,"::eq")]
  sequences "uniform width" fn_records 2
    (fun b => [(5,Observe.bit (b 0)),(8,Observe.bit (b 1))])
    (fun b => if !b 0 then [0] else if b 1 then [0,7,10] else [0,7])
    [(0,"::record_size",0),(7,"::all",7),(10,"::swap_words",10)] {stop := [13]} [5,8]
  rejectExchange fn_words 0 "4usize" "8usize" [[4]]
    [(2,"4usize>",4),(3,"8usize>",8)] {choices := [[(0,"4usize")]],stop := [4]}
  decisions "swap stride" fn_words 1 (fun b => [(0,arm (b 0) "4usize" "8usize")])
    (fun b => if b 0 then 4 else 8) [(2,"4usize>",4),(3,"8usize>",8)] {stop := [4]}
  sequences "word iteration" fn_byWidth 1 (fun b => [(4,arm (b 0) "Some" "None")])
    (fun b => if b 0 then [6] else []) [(6,"::flip",6)] {entry := 3,stop := [7]} [4]
  check "reverse and copy" fn_flip [[0,1,2,3,4,5]]
    [(0,"::index",0),(1,"::try_into",1),(2,"::unwrap",2),(3,"::reverse",3),
     (4,"::index_mut",4),(5,"::copy_from_slice",5)] [] {}
  rejectChanges data_fn_swap order [(4,"_12",.use (.copy "(*_9).rel" .other)),
    (18,"_99",.use (.copy "(*_5).rela_plt_sec" .other))]
  rejectChanges data_fn_records whole
    [(4,"_14",.binary (.add .panic) (.copy "_7" .usize) (.copy "_9" .usize))]
  IO.println "Packed relocation layouts, field widths and byte-swap paths checked"

end SwapChecks

def main := SwapChecks.verify
