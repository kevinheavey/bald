import Decision
import Operands
import Control_bald_resolve_walk
import Control_bald_resolve_shards

/-! How a shard finds the number of a symbol's name. Map entries and file
slots use the same shard base. Only a keyed symbol loads the temporary slot.
Both kinds store the rebased number through the slot at the suffix index.
ShardWalk assumes the results as laws of its table. -/
open Aeneas.Control Aeneas.Control.Data Observe
namespace ShardSlots

private def atomic (op : String) (args : List Arg) :=
  Rhs.call ("core::sync::atomic::{core::sync::atomic::Atomic<u32, " ++
    "core::sync::atomic::private::Align4<u32>>}::" ++ op) args

-- Ordering's first variant is Relaxed.
private def relaxed := Rhs.construct "core::sync::atomic::Ordering" (some 0) []

private def id (op : String) := Rhs.call ("bald_resolve_shard_state::{bald_resolve_shard_state::ShardGlobalId}::" ++ op)

private def occ (op arg : String) := Rhs.call ("bald_resolve_occ::{bald_resolve_occ::Occ}::" ++ op) [.move arg .other]

/-- The map's entries get the base that the region below also gets. -/
private def shard (t : Table) := writes t [
  (0,"_3",.use (.move "_2.0" .other)),(0,"_4",.use (.copy "_3.0" .usize)),
  (0,"_5",.use (.move "_3.1.0.0.2" .other)),(0,"_6",.use (.move "_3.1.0.1" .other)),(0,"_9",.use (.copy "_4" .usize)),
  (0,"_8",.use (.copy "(*(*_1)._0)[copy _9]" .u32)),(0,"_12",.other "&two-phase-mut _5"),
  (0,"_11",.call "hashbrown#1::table::{hashbrown#1::table::HashTable<T, A>}::iter_mut" [.move "_12" .other]),
  (82,"_17",.use (.move "(_14 as variant core::option::Option::Some)._0" .other)),
  (82,"_19",.other "&two-phase-mut (*_17)"),(82,"_20",.use (.copy "_8" .u32)),
  (82,"_18",.call "bald_resolve_names::{bald_resolve_names::ShardEntry}::rebase"
    [.move "_19" .other,.move "_20" .u32]),
  (5,"_23",.use (.copy "_4" .usize)),(5,"_24",.use (.copy "_8" .u32)),
  (5,"_26",.other "&two-phase-mut (*_6) with_metadata(read _6.metadata)"),
  (6,"_21",.call "bald_resolve_walk::region::{bald_resolve_walk::region::Region<'a, 'link, EXCLUDE>}::new" [
    .move "_22" .other,.move "_23" .usize,.move "_24" .u32,.move "_25" .bool,.move "_26" .other,.move "_27" .bool])]

private def enter (t : Table) := writes t [
  (0,"_5",.use (.copy "_2" .usize)),(0,"_3",.use (.copy "(*(*_1).names.per_file)[copy _5].0" .other)),
  (0,"_4",.use (.copy "(*(*_1).names.per_file)[copy _5].1" .other)),
  (0,"_6",.other "&(*_3) with_metadata(read _3.metadata)"),(0,"(*_1).occurrences",.use (.move "_6" .other)),
  (0,"_9",.use (.copy "_2" .usize)),(0,"_7",.use (.copy "(*(*_1).names.slots)[copy _9].0" .other)),
  (0,"_8",.use (.copy "(*(*_1).names.slots)[copy _9].1" .usize)),
  (0,"_10",.other "&(*_7) with_metadata(read _7.metadata)"),(0,"(*_1).slots",.use (.move "_10" .other)),
  (0,"_11",.use (.copy "_8" .usize)),(0,"(*_1).first",.use (.move "_11" .usize)),
  (0,"_14",.use (.copy "(*_1).shard" .usize)),(0,"_13",.use (.copy "(*_4)[copy _14]" .u32)),
  (0,"_12",.cast .usize (.move "_13" .u32)),(0,"_18",.use (.copy "(*_1).shard" .usize)),
  (0,"_19",.binary (.add .panic) (.copy "_18" .usize) (.int .usize 1)),(0,"_17",.use (.move "_19" .usize)),
  (0,"_16",.use (.copy "(*_4)[copy _17]" .u32)),(0,"_15",.cast .usize (.move "_16" .u32)),
  (0,"_0",.construct "()<usize, usize>" none [.move "_12" .usize,.move "_15" .usize])]

private def slot (t : Table) := writes t [
  (4,"_9",.use (.copy "_3" .usize)),(4,"_8",.other "&(*(*_1).occurrences)[copy _9]"),
  (4,"_11",.use (.copy "(*_8).0" .u32)),(4,"_10",.cast .usize (.move "_11" .u32)),
  (4,"_14",.use (.copy "_10" .usize)),(4,"_15",.use (.copy "(*_1).first" .usize)),
  (4,"_16",.binary (.sub .panic) (.copy "_14" .usize) (.copy "_15" .usize)),(4,"_13",.use (.move "_16" .usize)),
  (4,"_12",.other "&(*(*_1).slots)[copy _13]"),(4,"_19",.other "&(*_8)"),(4,"_18",occ "keyed" "_19")]

private def number (t : Table) := writes t [
  (6,"_21",.other "&(*_12)"),(6,"_22",relaxed),(6,"_20",atomic "load" [.move "_21" .other,.move "_22" .other]),
  (7,"_23",.use (.copy "_20" .u32)),(7,"_24",.use (.copy "(*_1).base" .u32)),
  (7,"_25",.other "&(*(*_1).names.word_bases) with_metadata(read (*_1).names.word_bases.metadata)"),
  (7,"_26",.other "&(*(*_1).names.word_bits) with_metadata(read (*_1).names.word_bits.metadata)"),
  (7,"_17",.call "bald_resolve_walk::region::keyed_local"
    [.move "_23" .u32,.move "_24" .u32,.move "_25" .other,.move "_26" .other]),
  (9,"_27",.other "&(*_8)"),(9,"_17",occ "local" "_27")]

private def publish (t : Table) := writes t [
  (11,"_29",.use (.copy "_17" .u32)),(11,"_28",id "from_u32" [.move "_29" .u32]),
  (12,"_31",.other "&(*_12)"),(12,"_34",.use (.copy "_28" .other)),(12,"_35",.use (.copy "(*_1).base" .u32)),
  (12,"_33",id "rebase" [.move "_34" .other,.move "_35" .u32]),
  (13,"_32",.call "bald_input_types::{bald_input_types::GlobalId}::get" [.move "_33" .other]),
  (14,"_36",relaxed),(14,"_30",atomic "store" [.move "_31" .other,.move "_32" .u32,.move "_36" .other]),
  (15,"_37",.use (.copy "_10" .usize)),(15,"_38",.use (.copy "_28" .other)),
  (15,"_41",.other "&(*_8)"),(15,"_40",occ "name" "_41"),(17,"_39",.use (.bool true)),(18,"_39",.use (.bool false)),
  (19,"_0",.construct "bald_resolve_walk::Occurrence" none [.move "_37" .usize,.move "_38" .other,.move "_39" .bool])]

open Control_bald_resolve_walk Control_bald_resolve_shards in
def checkFlow : IO Unit := do
  sequences "map entries" fn_publish 1 (fun b => [(4,arm (b 0) "Some" "None")])
    (fun b => if b 0 then ["rebase"] else ["region"])
    [(82,"::rebase","rebase"),(6,"::new","region")] {entry := 4,stop := [3,7]} [4]
  sequences "number" fn_number 3
    (fun b => [(0,arm (b 0) "Some" "*"),(5,bit (b 1)),(16,arm (b 2) "Wrapped" "*")])
    (fun b => (if b 0 then ["ahead"] else []) ++ ["keyed"] ++ (if b 1 then ["load","rank"] else ["local"]) ++
      ["id","rebase","get","write","name",if b 2 then "wrapped" else "original"])
    [(1,"::step","ahead"),(4,"::keyed","keyed"),(6,"::load","load"),(7,"::keyed_local","rank"),
      (9,"::local","local"),(11,"::from_u32","id"),(12,"::rebase","rebase"),(13,"::get","get"),
      (14,"::store","write"),(15,"::name","name"),(17,"const true","wrapped"),(18,"const false","original")]
    {} [0,5,16]

open Control_bald_resolve_walk Control_bald_resolve_shards in
def checkInputs : IO Unit := do
  rejectChanges data_fn_publish shard [
    (0,"_9",.use (.int .usize 0)),(0,"_8",.use (.int .u32 0)),(82,"_19",.other "&two-phase-mut _5"),
    (82,"_20",.use (.int .u32 0)),(5,"_23",.use (.int .usize 0)),(5,"_24",.use (.int .u32 0)),
    (5,"_26",.other "&two-phase-mut (*_7) with_metadata(read _7.metadata)")]
  rejectChanges data_fn_enter enter [
    (0,"_5",.use (.copy "(*_1).shard" .usize)),(0,"_9",.use (.copy "(*_1).shard" .usize)),
    (0,"_14",.use (.copy "_2" .usize)),(0,"_18",.use (.copy "_2" .usize)),
    (0,"_19",.binary (.add .panic) (.copy "_18" .usize) (.int .usize 2)),
    (0,"_16",.use (.copy "(*_4)[copy _14]" .u32)),(0,"(*_1).first",.use (.move "_9" .usize)),
    (0,"_0",.construct "()<usize, usize>" none [.move "_15" .usize,.move "_12" .usize])]
  rejectChanges data_fn_number slot [
    (4,"_9",.use (.copy "_2" .usize)),(4,"_11",.use (.copy "(*_8).1" .u32)),(4,"_14",.use (.copy "_3" .usize)),
    (4,"_15",.use (.int .usize 0)),(4,"_16",.binary (.add .panic) (.copy "_14" .usize) (.copy "_15" .usize)),
    (4,"_12",.other "&(*(*_1).slots)[copy _10]")]
  rejectChanges data_fn_number number [
    (6,"_21",.other "&(*_8)"),(6,"_20",atomic "store" [.move "_21" .other,.move "_22" .other]),
    (7,"_23",.use (.copy "_11" .u32)),(7,"_24",.use (.int .u32 0)),
    (7,"_25",.other "&(*(*_1).names.word_bits) with_metadata(read (*_1).names.word_bits.metadata)"),
    (9,"_27",.other "&(*_12)")]
  rejectChanges data_fn_number publish [
    (11,"_29",.use (.copy "_11" .u32)),(12,"_31",.other "&(*_8)"),(12,"_35",.use (.int .u32 0)),
    (14,"_30",atomic "store" [.move "_31" .other,.move "_17" .u32,.move "_36" .other]),
    (15,"_37",.use (.copy "_3" .usize)),(15,"_38",.use (.copy "_33" .other)),
    (17,"_39",.use (.bool false)),(18,"_39",.use (.bool true))]

end ShardSlots

def main : IO Unit := do
  ShardSlots.checkFlow
  ShardSlots.checkInputs
  IO.println "Checked shard bases, file ranges, keyed slot reads and file ID publication."
