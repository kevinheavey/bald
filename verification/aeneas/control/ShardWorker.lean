import Decision
import Operands
import Control_bald_resolve_shards

/-! Follow a shard worker. It numbers the names with a key, range by
range, then all others through `number_names`. -/
open Aeneas.Control Aeneas.Control.Data Observe Control_bald_resolve_shards
namespace ShardWorker

private def keyed (t : Table) := writes t [
  (0,"_3",.use (.move "_2.0" .other)),(0,"_4",.use (.copy "_3.0" .usize)),
  (0,"_5",.use (.move "_3.1" .other)),(0,"_6",.use (.int .u32 0)),
  (0,"_8",.use (.move "_5" .other)),
  (0,"_7",.call ("alloc::vec::{impl core::iter::traits::collect::IntoIterator<T, " ++
    "alloc::vec::into_iter::IntoIter<T, A>> for alloc::vec::Vec<T>}::into_iter") [.move "_8" .other]),
  (1,"_9",.use (.move "_7" .other)),(2,"_12",.other "&mut _9"),
  (2,"_11",.other "&two-phase-mut (*_12)"),
  (2,"_10",.call ("alloc::vec::into_iter::{impl core::iter::traits::iterator::Iterator<T> " ++
    "for alloc::vec::into_iter::IntoIter<T, A>}::next") [.move "_11" .other]),
  (27,"_13",.use (.copy "(_10 as variant core::option::Option::Some)._0.0" .usize)),
  (27,"_14",.use (.move "(_10 as variant core::option::Option::Some)._0.1" .other)),
  (27,"_15",.use (.move "(_10 as variant core::option::Option::Some)._0.2" .other)),
  (27,"_17",.other "&(*(*_1)._0) with_metadata(read (*_1)._0.metadata)"),
  (27,"_18",.use (.copy "_13" .usize)),
  (27,"_19",.other "&two-phase-mut (*_14) with_metadata(read _14.metadata)"),
  (27,"_20",.other "&two-phase-mut (*_15) with_metadata(read _15.metadata)"),
  (27,"_21",.use (.copy "_6" .u32)),
  (27,"_16",.call "bald_resolve_names::number_range" [.move "_17" .other,.move "_18" .usize,
    .move "_19" .other,.move "_20" .other,.move "_21" .u32]),
  (28,"_6",.use (.move "_16" .u32))]

/-- The names without a key get their numbers from `number_names`, behind the keyed ones. NumberedNames.lean proves what it does. -/
private def number (t : Table) :=
  (match at? t 13 "_30" with
   | some (.construct ty none args) => ty.startsWith "bald_resolve_shards::ShardSymbols<" &&
       args == [.move "_31" .usize,.move "_32" .other,.move "_36" .other,.move "_40" .other,
         .int .usize 0,.move "_44" .other,.move "_47" .bool]
   | _ => false) &&
  (match at? t 13 "_53" with
   | some (.construct ty none args) => ty.startsWith "bald_resolve_shards::ShardNames<" && args == [.move "_54" .other]
   | _ => false) &&
  writes t [
    (8,"_26",.call "hashbrown#1::table::{hashbrown#1::table::HashTable<T, A>}::with_capacity_in"
      [.move "_27" .usize,.move "_28" .other]),
    (9,"_31",.use (.copy "_4" .usize)),
    -- The places, new names and masks of all files.
    (9,"_35",.other "&(*(*_1)._3)"),(10,"_39",.other "&(*(*_1)._4)"),(11,"_43",.other "&(*(*_1)._5)"),
    (13,"_50",.other "&mut _30"),(13,"_49",.other "&two-phase-mut (*_50)"),
    (13,"_55",.other "&mut _26"),(13,"_54",.other "&two-phase-mut (*_55)"),
    (13,"_52",.other "&mut _53"),(13,"_51",.other "&two-phase-mut (*_52)"),
    (13,"_57",.other "&(*(*_1)._6) with_metadata(read (*_1)._6.metadata)"),
    (13,"_56",.call "core::slice::{[T]}::len" [.move "_57" .other]),
    (14,"_58",.use (.copy "_6" .u32)),
    (14,"_48",.call "bald_resolve_names::number::number_names"
      [.move "_49" .other,.move "_51" .other,.move "_56" .usize,.move "_58" .u32])]

private def finish (t : Table) := writes t [
  (15,"_62",.use (.copy "_6" .u32)),(15,"_61",.cast .usize (.move "_62" .u32)),
  (15,"_64",.use (.copy "_48" .u32)),(15,"_63",.cast .usize (.move "_64" .u32)),
  (15,"_65",.binary (.add .panic) (.copy "_61" .usize) (.copy "_63" .usize)),
  (15,"_60",.use (.move "_65" .usize)),
  (15,"_67",.cast .usize (.read "bald_resolve_shard_state::LOCAL_MASK" .u32)),
  (15,"_68",.binary (.add .panic) (.copy "_67" .usize) (.int .usize 1)),
  (15,"_66",.use (.move "_68" .usize)),
  (15,"_59",.binary .le (.move "_60" .usize) (.move "_66" .usize)),
  (16,"_70",.use (.copy "_6" .u32)),(16,"_71",.use (.copy "_48" .u32)),
  (16,"_72",.use (.move "_26" .other)),
  (16,"_0",.construct ("()<u32, u32, hashbrown#1::table::HashTable<" ++
    "bald_resolve_names::ShardEntry, bald_input_storage::ArenaAlloc>>") none
    [.move "_70" .u32,.move "_71" .u32,.move "_72" .other])]

def checkFlow : IO Unit := do
  for (pc,test) in [(3,Test.variant "_10"),(15,.value "move _59")] do
    let some block := fn_worker[pc]?.join | throw (IO.userError s!"missing bb{pc}")
    let .switch actual .. := block.exit | throw (IO.userError s!"missing switch at bb{pc}")
    unless actual == test do throw (IO.userError s!"unexpected test at bb{pc}")
  check "start worker" fn_worker [[0,1]]
    [(0,"::into_iter",0),(2,"::next",1)] [] {stop := [2]}
  sequences "number shard ranges" fn_worker 1 (fun b => [(3,arm (b 0) "Some" "None")])
    (fun b => if b 0 then ["number","carry","next"] else ["allocate","files","names","limit"])
    [(27,"::number_range","number"),(28,"move _16","carry"),(2,"::next","next"),
      (8,"::with_capacity_in","allocate"),(13,"::len","files"),(14,"::number_names","names"),
      (15,"::LOCAL_MASK","limit")] {entry := 3,stop := [2,15]} [3]
  sequences "limit" fn_worker 1 (fun b => [(15,bit (b 0))])
    (fun b => [if b 0 then "return" else "panic"])
    [(16,"_0 =","return"),(21,"::from_str","panic")] {entry := 15,stop := [21]} [15]

def checkInputs : IO Unit := do
  rejectChanges data_fn_worker keyed [
    (0,"_6",.use (.int .u32 1)),(27,"_18",.use (.copy "_4" .usize)),
    (27,"_21",.use (.int .u32 0)),(28,"_6",.use (.move "_21" .u32))]
  rejectChanges data_fn_worker number [
    (9,"_31",.use (.int .usize 0)),(13,"_55",.other "&mut _30"),(13,"_57",.other "&(*(*_1)._3)"),
    (14,"_58",.use (.int .u32 0)),
    (14,"_48",.call "bald_resolve_names::number::number_names"
      [.move "_49" .other,.move "_51" .other,.move "_31" .usize,.move "_58" .u32])]
  rejectChanges data_fn_worker finish [
    (15,"_64",.use (.copy "_6" .u32)),(15,"_68",.use (.move "_67" .usize)),
    (15,"_59",.binary .lt (.move "_60" .usize) (.move "_66" .usize)),
    (16,"_70",.use (.copy "_48" .u32))]

end ShardWorker

def main : IO Unit := do
  ShardWorker.checkFlow
  ShardWorker.checkInputs
  IO.println "Checked the ranges of keys, the call that numbers the other names, and the limit of a shard."
