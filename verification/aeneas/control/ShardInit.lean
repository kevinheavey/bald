import Decision
import Operands
import Control_bald_resolve_walk
import Control_bald_resolve_shards

/-! The ready bit is set only after writing a fresh global. An
already-set bit leads to an initialized borrow of that same slot.
After the walk the count determines the exposed prefix. -/
open Aeneas.Control Aeneas.Control.Data Observe
namespace ShardInit

private def ready (op : String) (args : List Arg) :=
  Rhs.call ("bald_resolve_shard_state::{bald_resolve_shard_state::InitializedGlobals}::" ++ op) args

private def slot (op : String) (args : List Arg) :=
  Rhs.call ("core::mem::maybe_uninit::{core::mem::maybe_uninit::MaybeUninit<T>}::" ++ op) args

private def new (t : Table) : Bool := Id.run do
  let some (.construct _ none (_ :: args)) := at? t 3 "_0" | return false
  return args.take 5 == [.move "_17" .usize,.move "_18" .u32,.move "_19" .bool,.move "_20" .other,.move "_21" .other] &&
    writes t [
      (0,"_9",.other "&(*_5) with_metadata(read _5.metadata)"),
      (0,"_8",.call "core::slice::{[T]}::len" [.move "_9" .other]),(1,"_7",ready "new" [.move "_8" .usize]),
      (3,"_17",.use (.copy "_2" .usize)),(3,"_18",.use (.copy "_3" .u32)),
      (3,"_20",.other "&mut (*_5) with_metadata(read _5.metadata)"),(3,"_21",.use (.move "_7" .other))]

private def visit (t : Table) := writes t [
  (0,"_8",.use (.copy "_4" .other)),
  (0,"_7",.call "bald_resolve_shard_state::{bald_resolve_shard_state::ShardGlobalId}::index" [.move "_8" .other]),
  (1,"_6",.other "&mut (*(*_1).globals)[copy _7]"),(1,"_11",.other "&(*_1).ready"),(1,"_12",.use (.copy "_4" .other)),
  (1,"_10",ready "missing" [.move "_11" .other,.move "_12" .other]),
  (3,"_15",.other "&two-phase-mut (*_6)"),(3,"_19",.use (.copy "(*_1).names" .other)),
  (3,"_20",.use (.copy "_2" .usize)),(3,"_23",.use (.copy "_3" .usize)),
  (3,"_22",.other "&(*(*_1).occurrences)[copy _23]"),(3,"_21",.other "&(*_22)"),
  (3,"_18",.call "bald_resolve_walk::region::name_of" [.move "_19" .other,.move "_20" .usize,.move "_21" .other]),
  (4,"_17",.other "&(*_18) with_metadata(read _18.metadata)"),
  (4,"_16",.call "bald_resolve_types::{bald_resolve_types::Global<'link>}::undefined" [.move "_17" .other]),
  (5,"_14",slot "write" [.move "_15" .other,.move "_16" .other]),
  (6,"_25",.other "&two-phase-mut (*_1).ready"),(6,"_26",.use (.copy "_4" .other)),
  (6,"_24",ready "mark" [.move "_25" .other,.move "_26" .other]),
  (7,"_13",.other "&mut (*_14)"),(7,"_9",.other "&mut (*_13)"),(8,"_29",.other "&two-phase-mut (*_6)"),
  (8,"_28",slot "assume_init_mut" [.move "_29" .other]),
  (9,"_27",.other "&mut (*_28)"),(9,"_9",.other "&mut (*_27)"),
  (10,"_5",.other "&mut (*_9)"),(10,"_0",.other "&mut (*_5)")]

private def expose (t : Table) : Bool := Id.run do
  let some (.construct _ none pair) := at? t 3 "_6" | return false
  return pair == [.move "_7" .other,.move "_8" .other] && writes t [
    (0,"_4",.other "&_1.ready"),(0,"_3",ready "count" [.move "_4" .other]),
    (2,"_7",.other "&_3"),(2,"_10",.other "&(*_1.globals) with_metadata(read _1.globals.metadata)"),
    (2,"_9",.call "core::slice::{[T]}::len" [.move "_10" .other]),(3,"_8",.other "&_9"),
    (3,"_11",.use (.copy "_6.0" .other)),(3,"_12",.use (.copy "_6.1" .other)),
    (3,"_14",.use (.copy "(*_11)" .usize)),(3,"_15",.use (.copy "(*_12)" .usize)),
    (3,"_13",.binary .eq (.move "_14" .usize) (.move "_15" .usize)),
    (6,"_27",.other "&mut (*_1.globals) with_metadata(read _1.globals.metadata)"),
    (6,"_29",.use (.copy "_3" .usize)),
    (6,"_28",.construct "core::ops::range::RangeTo<usize>" none [.move "_29" .usize]),
    (6,"_26",.call "core::slice::index::{impl core::ops::index::IndexMut<I, Clause0_Output> for [T]}::index_mut"
      [.move "_27" .other,.move "_28" .other]),
    (7,"_25",.other "&two-phase-mut (*_26) with_metadata(read _26.metadata)"),
    (7,"_24",.call "core::mem::maybe_uninit::{[core::mem::maybe_uninit::MaybeUninit<T>]}::assume_init_mut"
      [.move "_25" .other])]

/-- The region that the walk fills is the one that `finish` exposes. The places of names
defined twice leave the shard in between, and its errors after it. -/
private def caller (t : Table) := writes t [
  (13,"_42",.other "&(*(*_1)._3)"),(13,"_41",.other "&(*_42)"),(13,"_44",.other "&mut _21"),
  (13,"_43",.other "&two-phase-mut (*_44)"),(13,"_45",.other "&two-phase-mut (*_7) with_metadata(read _7.metadata)"),
  (13,"_47",.other "&mut _28"),(13,"_46",.other "&two-phase-mut (*_47)"),(13,"_49",.other "&mut _29"),
  (13,"_48",.other "&two-phase-mut (*_49)"),
  (13,"_40",.call "bald_resolve_walk::walk_shard" [
    .move "_41" .other,.move "_43" .other,.move "_45" .other,.move "_46" .other,.move "_48" .other]),
  (14,"_51",.other "&_29.places"),(14,"_50",.call "alloc::vec::{alloc::vec::Vec<T>}::is_empty" [.move "_51" .other]),
  (17,"_54",.other "&mut _29.places"),(17,"_53",.other "&two-phase-mut (*_54)"),
  (17,"_52",.call "core::mem::take" [.move "_53" .other]),
  (21,"_63",.use (.move "_21" .other)),
  (21,"_62",.call "bald_resolve_walk::region::{bald_resolve_walk::region::Region<'a, 'link, EXCLUDE>}::finish"
    [.move "_63" .other]),
  (27,"_78",.use (.move "_29.errors" .other))]

open Control_bald_resolve_walk Control_bald_resolve_shards in
def checkFlow : IO Unit := do
  sequences "first visit" fn_global 1 (fun b => [(2,bit (b 0))])
    (fun b => ["index","test"] ++ if b 0 then ["spelling","undefined","write","mark"] else ["borrow"])
    [(0,"::index","index"),(1,"::missing","test"),(3,"::name_of","spelling"),(4,"::undefined","undefined"),
      (5,"::write","write"),(6,"::mark","mark"),(8,"::assume_init_mut","borrow")] {} [2]
  sequences "initialized prefix" fn_finish 2 (fun b => [(1,bit (b 0)),(3,bit (b 1))])
    (fun b => ["count"] ++ (if b 0 then ["compare"] else []) ++
      if b 0 && !b 1 then ["panic"] else ["slice","borrow"])
    [(0,"::count","count"),(3,"_13 =","compare"),(5,"_16 =","panic"),(6,"::index_mut","slice"),
      (7,"::assume_init_mut","borrow")] {stop := [5,8]} [1,3]
  sequences "walk" fn_publish 1 (fun b => [(15,bit (b 0))])
    (fun b => ["region","walk"] ++ (if b 0 then [] else ["places"]) ++ ["finish"])
    [(6,"::new","region"),(13,"::walk_shard","walk"),(18,"::with<","places"),(21,"::finish","finish")]
    {entry := 5,stop := [22]} [15]

open Control_bald_resolve_walk Control_bald_resolve_shards in
def checkInputs : IO Unit := do
  rejectChanges data_fn_region new [
    (0,"_9",.other "&(*_1.files) with_metadata(read _1.files.metadata)"),(1,"_7",ready "new" [.int .usize 0]),
    (3,"_18",.use (.int .u32 0)),(3,"_17",.use (.int .usize 0))]
  rejectChanges data_fn_global visit [
    (1,"_6",.other "&mut (*(*_1).globals)[copy _2]"),(1,"_12",.use (.copy "_3" .other)),
    (3,"_15",.other "&two-phase-mut (*_1)"),(3,"_20",.use (.copy "_3" .usize)),(3,"_23",.use (.copy "_2" .usize)),
    (6,"_26",.use (.copy "_2" .other)),(7,"_9",.other "&mut (*_6)"),(8,"_29",.other "&two-phase-mut (*_14)")]
  rejectChanges data_fn_finish expose [
    (2,"_7",.other "&_9"),(3,"_13",.binary .ne (.move "_14" .usize) (.move "_15" .usize)),
    (6,"_29",.use (.copy "_9" .usize)),(7,"_25",.other "&two-phase-mut (*_1.globals)")]
  rejectChanges data_fn_publish caller [
    (13,"_44",.other "&mut _28"),(13,"_45",.other "&two-phase-mut (*_6) with_metadata(read _6.metadata)"),
    (13,"_49",.other "&mut _28"),(17,"_54",.other "&mut _29.errors"),(21,"_63",.use (.move "_28" .other))]

end ShardInit

def main : IO Unit := do
  ShardInit.checkFlow
  ShardInit.checkInputs
  IO.println "Checked first writes, ready marks, later borrows and the initialized prefix."
