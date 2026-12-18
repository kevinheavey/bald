import Decision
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

theorem callers :
    sortArgs 143 "_325" (.bool false) (.bool true) &&
    sortArgs 172 "_374" (.move "_395" .bool) (.move "_396" .bool) &&
    sortArgs 192 "_439" (.bool false) (.bool true) &&
    sortArgs 212 "_472" (.bool false) (.move "_494" .bool) &&
    writes data_fn_writeDynamic [(172,"_395",.use (.copy "(*_48).lld" .bool)),
      (172,"_397",.use (.copy "(*_48).no_combreloc" .bool)),(172,"_396",.not (.move "_397" .bool)),
      (212,"_495",.use (.copy "(*_48).no_combreloc" .bool)),(212,"_494",.not (.move "_495" .bool))] := by
  decide +kernel

def regions : IO Unit := do
  require fn_dynamic [(31,"::write_pie_relative"),(49,"::write_pie_relative"),(83,"::check_end"),
    (392,"::write_pie_relative")]
  require fn_relative [(28,"::put_relocation_runs")]
  require fn_runs [(33,"::write_runs")]
  require fn_checkEnd [(0,"::expected_end"),(5,"::not")]
  decisions "check prefix" fn_checkEnd 2
    (fun b => [(3,residual (b 0)),(6,bit (b 1))])
    (fun b => !b 0 && !b 1)
    [(12,"::Err",false),(14,"::Ok",true),(15,"::from_residual",false)] {} [3,6]
  require fn_writeDynamic [(130,".no_combreloc"),(156,".lld"),(181,"::span"),
    (205,"::filter"),(212,"::sort"),(273,"::swap_tables")]
  require fn_writeDynamic12Once [(2,"::joined")]
  require fn_writeDynamic15Mut [(0,"::has_ifunc")]
  require fn_writeDynamic17Mut [(0,"::has_ifunc")]
  require fn_writeDynamic18Once [(1,"::is_nobits")]
  sequences "join" fn_writeDynamic 2
    (fun b => [(130,bit (!b 0)),(133,arm (b 1) "Some" "*"),(136,"Continue"),(139,"Continue")])
    (fun b => if b 0 && b 1 then [true] else []) [(143,"::sort",true)]
    {entry := 130,stop := [151]} [130,133]
  sequences "pool" fn_writeDynamic 3
    (fun b => [(155,arm (b 0) "Some" "*"),(156,bit (b 1)),(159,bit (b 2))])
    (fun b => if b 0 && (b 1 || b 2) then [true] else []) [(172,"::sort",true)]
    {entry := 155,stop := [175]} [155,156,159]
  sequences "span and section" fn_writeDynamic 3
    (fun b => [(175,arm (b 0) "Some" "*"),(178,bit (b 1)),(182,arm (b 2) "Some" "*"),
      (185,"Continue"),(188,"Continue")])
    (fun b => if b 0 && b 1 then (if b 2 then [true,false] else [false]) else [])
    [(192,"::sort",true),(200,"::into_iter",false)] {entry := 175,stop := [200,217]} [175,178,182]

end OrderSort

def main : IO Unit := do
  OrderSort.partition
  OrderSort.runs
  OrderSort.regions
  IO.println "Checked stable relocation sort paths, count/scatter steps, prefix checks and callers."
