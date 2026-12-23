import Decision
import Operands
import Scalar
import DynOrderMir
import Control_bald_output_reloc_order
import Control_bald_output_record_copy
import Control_bald_bucket_sort
import Control_bald_output_dyn
import Control_bald_output_dyn_relocs

/-! The partition, the sort within one category, and the callers that
select the joined region, pool, split-host span and individual sections. -/
open Aeneas.Control.Data Observe Relr.Dynamic.Order
open Control_bald_output_reloc_order Control_bald_output_record_copy
open Control_bald_output_dyn Control_bald_output_dyn_relocs
namespace OrderSort
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

private def step (p : String) (n : Nat) : Rhs :=
  .binary (.add .panic) (.copy p .usize) (.int .usize n)

def counts (t : Table) := writes t [
  (11,"_21",step "_4[copy _18]" Mir.countStep),
  (11,"_4[copy _18]",.use (.move "_21" .usize)),
  (11,"_25",step "_5[copy _22]" Mir.countStep),
  (11,"_5[copy _22]",.use (.move "_25" .usize)),
  (7,"_32",step "_4[copy _29]" Mir.countStep),
  (7,"_4[copy _29]",.use (.move "_32" .usize))]

def scatter (t : Table) := writes t [
  (8,"_23",.use (.copy "(*_16)" .usize)),
  (9,"_25",step "(*_16)" Mir.scatterStep),(9,"(*_16)",.use (.move "_25" .usize))]

def total (t : Table) (i j : Nat) : Option Nat := do
  let r ← Math.run t [("_4",i),("_6",j)] [(0,["_8","_0"])]
  r.lookup "_0"

theorem combineCounts (i j : Nat) : total data_fn_sum i j = some (i + j) := by rfl

theorem moves :
    counts data_fn_counts && scatter data_fn_scatter &&
    writes data_fn_firstCategory [(1,"_0",.use (.copy "_4.0" .other))] &&
    writes data_fn_secondCategory [(1,"_0",.use (.copy "_4.0" .other))] &&
    writes data_fn_restKey [(1,"_4",.use (.copy "_6.1" .u64)),
      (1,"_5",.use (.copy "_6.2" .u64)),(1,"_10",.use (.copy "_4" .u64)),
      (1,"_11",.use (.copy "_5" .u64)),
      (1,"_0",.construct "()<u64, u64>" none [.move "_10" .u64,.move "_11" .u64])] &&
    writes data_fn_symbol [(1,"_0",.use (.copy "_4.1" .u64))] &&
    writes data_fn_offset [(1,"_0",.use (.copy "_4.2" .u64))] &&
    writes data_fn_sameSymbol [(2,"_0",.binary .eq (.move "_4" .u64) (.move "_8" .u64))] &&
    writes data_fn_checkEnd [(5,"_13",.cast .u64 (.move "_14" .usize)),
      (5,"_12",.binary .eq (.move "_13" .u64) (.move "_15" .u64))] := by decide +kernel

def partition : IO Unit := do
  require fn_partition [(0,"::iter"),(1,"::CHUNK"),(6,"::all"),(11,"::chunks"),
    (15,"::chunk_starts"),(24,"::for_each"),(25,"::assume_init"),(30,"::for_each")]
  require fn_counts [(0,"::as_chunks"),(5,"::first"),(9,"::from_fn")]
  require fn_starts [(10,"::sum"),(11,"panic.+")]
  require fn_add [(0,"::scatter")]
  require fn_scatter [(1,"::zip"),(8,"::call_mut")]
  require fn_emit [(0,"::copy_from_slice")]
  rejectChanges data_fn_counts counts [(11,"_21",step "_4[copy _18]" 2),
    (11,"_25",step "_5[copy _22]" 2),(7,"_32",step "_4[copy _29]" 2)]
  rejectChanges data_fn_scatter scatter [(9,"_25",step "(*_16)" 2)]
  rejectChanges data_fn_sum (fun t => total t 5 2 == some 7)
    [(0,"_8",.binary (.sub .panic) (.copy "_4" .usize) (.copy "_6" .usize))]

def span (t : Table) := writes t [
  (36,"_54",.use (.copy "(*_5)" .usize)),(36,"_55",.use (.copy "_33" .usize)),
  (36,"_53",.construct "core::ops::range::Range<usize>" none [.move "_54" .usize,.move "_55" .usize]),
  (36,"_51",.call "bald_parallel_write::image::{bald_parallel_write::image::ImageMut<'a>}::get_mut"
    [.move "_52" .other,.move "_53" .other]),
  (37,"_50",.call "core::option::{core::option::Option<T>}::and_then" [.move "_51" .other,.move "_56" .other])]

def copyRuns (t : Table) := writes t [
  (0,"_3",.use (.move "_2.0" .other)),(0,"_6",.use (.move "_1._1" .other)),
  (0,"_7",.use (.copy "(*_1._2)" .bool)),
  (0,"_0",.call "bald_output_record_copy::write_runs"
    [.move "_4" .other,.move "_5" .other,.int .usize 0,.move "_6" .other,.move "_7" .bool])]

theorem runSlice : span data_fn_runs && copyRuns data_fn_copyRuns := by decide +kernel

def runs : IO Unit := do
  require fn_records [(4,".lld"),(5,".combine"),(9,"::partition"),(14,"::partition_point"),
    (15,"::split_at_mut"),(16,"::is_sorted_by_key"),(20,"::all")]
  decisions "secondary key" fn_records 2
    (fun b => [(4,bit (b 0)),(5,bit (b 1))]) (fun b => Mir.rest (b 0) (b 1) 3 7)
    [(6,"::is_sorted_by_key",(3,7)),(29,"::partition",(0,0))] {entry := 4,stop := [6,29]} [4,5]
  sequences "sort one category" fn_records 2
    (fun b => [(17,bit (b 0)),(21,bit (b 1))])
    (fun b => if b 0 then [] else [b 1])
    [(22,"::stable_sort_slice_by_key",true),(24,"::sort_by_key",false)]
    {entry := 17,stop := [27]} [17,21]
  decisions "direct stable sort" Control_bald_bucket_sort.fn_stable 2
      (fun b => [(1,bit (b 0)),(4,bit (b 1))]) (fun b => b 0 || b 1)
      [(6,"::sort_by_key",true),(9,"::distribute",false)] {} [1,4]
  require Control_bald_bucket_sort.fn_distribute [(11,"::scatter"),(13,"::scatter")]
  require Control_bald_bucket_sort.fn_stableSortSliceByKey2Ref [(0,"::copy_from_slice")]

private def sortArgs (pc : Nat) (p : String) (lld combine : Arg) := Id.run do
  let some (.call "bald_output_reloc_order::sort" [_,_,_,_,x,y]) := at? data_fn_writeDynamic pc p
    | return false
  return x == lld && y == combine

private def gotFields := Id.run do
  let some (.construct ty none [.move "_208" .other]) := at? data_fn_writeDynamic 58 "_207"
    | return false
  let some (.construct info none (.move "_199" .bool :: _)) := at? data_fn_writeDynamic 77 "_198"
    | return false
  return ty.startsWith "bald_output_dyn::write_dynamic::{closure#7}<" &&
    info.startsWith "bald_output_dyn_records::context::RelocationInfo<"

theorem gotOrder :
    gotFields &&
    writes data_fn_writeDynamic [
      (52,"_200",.use (.copy "(*_48).lld" .bool)), (53,"_201",.use (.copy "(*_48).no_combreloc" .bool)),
      (54,"_203",.use (.copy "_12" .other)),
      (54,"_202",.call "bald_elf_types::{bald_elf_types::Arch}::is_x86_64" [.move "_203" .other]),
      (56,"_205",.other "&(*_49).input_relocations"),
      (56,"_204",.call "core::option::{core::option::Option<T>}::is_none" [.move "_205" .other]),
      (58,"_206",.use (.copy "(*_8).synthetic.got_sec" .other)),
      (58,"_199",.call "core::option::{core::option::Option<T>}::is_some_and"
        [.move "_206" .other,.move "_207" .other]),
      (62,"_199",.use (.bool false))] &&
    writes data_fn_relative [(27,"_50",.use (.constant "const INPUT_ONLY")),
      (28,"_51",.use (.copy "_6.got_first" .bool)),(67,"_112",.use (.constant "const INPUT_ONLY")),
      (68,"_113",.use (.copy "_6.got_first" .bool))] := by
  decide +kernel

theorem callers :
    sortArgs 156 "_340" (.bool false) (.bool true) &&
    sortArgs 186 "_394" (.move "_415" .bool) (.move "_416" .bool) &&
    sortArgs 206 "_459" (.bool false) (.bool true) &&
    sortArgs 226 "_492" (.bool false) (.move "_514" .bool) &&
    writes data_fn_writeDynamic [(186,"_415",.use (.copy "(*_48).lld" .bool)),
      (186,"_417",.use (.copy "(*_48).no_combreloc" .bool)),(186,"_416",.not (.move "_417" .bool)),
      (226,"_515",.use (.copy "(*_48).no_combreloc" .bool)),(226,"_514",.not (.move "_515" .bool))] := by
  decide +kernel

def regions : IO Unit := do
  require fn_dynamic [(31,"::write_pie_relative"),(49,"::write_pie_relative"),(83,"::check_end"),
    (392,"::write_pie_relative")]
  require fn_relative [(29,"::write_relative"),(47,"::put_relocation_runs"),(69,"::write_relative")]
  require fn_writeDynamic7Once [(1,".script_command"),(1,"::is_some")]
  -- GOT-first applies only to GNU, -z nocombreloc, x86-64, no
  -- input relocation layout and a scripted GOT. Check the preconditions
  -- for consulting the section, then both orders and the input-only case.
  decisions "scripted GOT" fn_writeDynamic 4
    (fun b => [(52,bit (b 0)),(53,bit (b 1)),(55,bit (b 2)),(57,bit (b 3))])
    (fun b => Mir.consultGot (b 0) (b 1) (b 2) (b 3))
    [(58,"::is_some_and",true),(62,"false",false)] {entry := 52,stop := [63]} [52,53,55,57]
  sequences "relative GOT" fn_relative 2
    (fun b => [(27,bit (b 0)),(28,bit (b 1)),(31,"Continue"),(49,"Continue"),
      (67,bit (b 0)),(68,bit (b 1)),(71,"Continue")])
    (fun b => Mir.relativeRuns (b 0) (b 1) [false] [true])
    [(29,"::write_relative",true),(47,"::put_relocation_runs",false),(69,"::write_relative",true)]
    {entry := 27,stop := [74]} [27,28,67,68]
  require fn_runs [(36,"::get_mut"),(37,"::and_then"),(38,"::internal_context")]
  require fn_copyRuns [(0,"::write_runs")]
  rejectChanges data_fn_runs span [(36,"_54",.use (.int .usize 0))]
  rejectChanges data_fn_copyRuns copyRuns [(0,"_0",.call "bald_output_record_copy::write_runs"
    [.move "_4" .other,.move "_5" .other,.int .usize 1,.move "_6" .other,.move "_7" .bool])]
  require fn_checkEnd [(0,"::expected_end"),(5,"::not")]
  decisions "check prefix" fn_checkEnd 2
    (fun b => [(3,residual (b 0)),(6,bit (b 1))])
    (fun b => !b 0 && !b 1)
    [(12,"::Err",false),(14,"::Ok",true),(15,"::from_residual",false)] {} [3,6]
  require fn_writeDynamic [(143,".no_combreloc"),(170,".lld"),(195,"::span"),
    (219,"::filter"),(226,"::sort"),(288,"::swap_tables")]
  require fn_writeDynamic13Once [(2,"::joined")]
  require fn_writeDynamic17Mut [(0,"::has_ifunc")]
  require fn_writeDynamic19Mut [(0,"::has_ifunc")]
  require fn_writeDynamic20Once [(1,"::is_nobits")]
  sequences "join" fn_writeDynamic 2
    (fun b => [(143,bit (!b 0)),(146,arm (b 1) "Some" "*"),(149,"Continue"),(152,"Continue")])
    (fun b => if b 0 && b 1 then [true] else []) [(156,"::sort",true)]
    {entry := 143,stop := [164]} [143,146]
  sequences "pool" fn_writeDynamic 3
    (fun b => [(169,arm (b 0) "Some" "*"),(170,bit (b 1)),(173,bit (b 2))])
    (fun b => if b 0 && (b 1 || b 2) then [true] else []) [(186,"::sort",true)]
    {entry := 169,stop := [189]} [169,170,173]
  sequences "span and section" fn_writeDynamic 3
    (fun b => [(189,arm (b 0) "Some" "*"),(192,bit (b 1)),(196,arm (b 2) "Some" "*"),
      (199,"Continue"),(202,"Continue")])
    (fun b => if b 0 && b 1 then (if b 2 then [true,false] else [false]) else [])
    [(206,"::sort",true),(214,"::into_iter",false)] {entry := 189,stop := [214,231]} [189,192,196]

end OrderSort

def main : IO Unit := do
  OrderSort.partition
  OrderSort.runs
  OrderSort.regions
  IO.println "Checked stable relocation sort paths, count/scatter steps, prefix checks, GOT order and callers."
