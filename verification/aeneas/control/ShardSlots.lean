import Decision
import Operands
import Control_bald_resolve_shards

/-! Shard resolution walks all records. Only the keyed branch can
load the temporary slot. Both branches rebase and store through the
slot borrowed at the suffix index computed from the record. -/
open Aeneas.Control Aeneas.Control.Data Observe Control_bald_resolve_shards
namespace ShardSlots

private def index (v i : String) :=
  Rhs.call ("alloc::vec::{impl core::ops::index::Index<I, Clause0_Output> " ++
    "for alloc::vec::Vec<T>}::index") [.move v .other,.move i .usize]

private def intoIter (x : String) :=
  Rhs.call ("core::iter::traits::collect::{impl core::iter::traits::collect::IntoIterator" ++
    "<Clause0_Item, I> for I}::into_iter") [.move x .other]

private def deref (x : String) :=
  Rhs.call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref" [.move x .other]

private def atomic (op : String) (args : List Arg) :=
  Rhs.call ("core::sync::atomic::{core::sync::atomic::Atomic<u32, " ++
    "core::sync::atomic::private::Align4<u32>>}::" ++ op) args

-- Ordering's first variant is Relaxed.
private def relaxed := Rhs.construct "core::sync::atomic::Ordering" (some 0) []

private def shard (t : Table) := writes t [
  (0,"_3",.use (.move "_2.0" .other)),(0,"_4",.use (.copy "_3.0" .usize)),
  (0,"_5",.use (.move "_3.1.0.0.2" .other)),(0,"_9",.use (.copy "_4" .usize)),
  (0,"_8",.use (.copy "(*(*_1)._0)[copy _9]" .u32)),(0,"_12",.other "&two-phase-mut _5"),
  (0,"_11",.call "hashbrown#1::table::{hashbrown#1::table::HashTable<T, A>}::iter_mut" [.move "_12" .other]),
  (1,"_10",intoIter "_11"),(2,"_13",.use (.move "_10" .other)),
  (3,"_16",.other "&mut _13"),(3,"_15",.other "&two-phase-mut (*_16)"),
  (3,"_14",.call ("hashbrown#1::table::{impl core::iter::traits::iterator::Iterator<&'a mut T> " ++
    "for hashbrown#1::table::IterMut<'a, T>}::next") [.move "_15" .other]),
  (211,"_17",.use (.move "(_14 as variant core::option::Option::Some)._0" .other)),
  (211,"_19",.other "&two-phase-mut (*_17)"),(211,"_20",.use (.copy "_8" .u32)),
  (211,"_18",.call "bald_resolve_names::{bald_resolve_names::ShardEntry}::rebase"
    [.move "_19" .other,.move "_20" .u32])]

private def files (t : Table) := writes t [
  (12,"_38",.other "&(*(*_1)._1) with_metadata(read (*_1)._1.metadata)"),
  (12,"_37",.call "core::slice::{[T]}::iter" [.move "_38" .other]),
  (13,"_36",.call "core::iter::traits::iterator::Iterator::enumerate" [.move "_37" .other]),
  (14,"_35",intoIter "_36"),(15,"_39",.use (.move "_35" .other)),
  (16,"_42",.other "&mut _39"),(16,"_41",.other "&two-phase-mut (*_42)"),
  (16,"_40",.call ("core::iter::adapters::enumerate::{impl core::iter::traits::iterator::Iterator<" ++
    "(usize, Clause0_Item)> for core::iter::adapters::enumerate::Enumerate<I>}::next") [.move "_41" .other]),
  (81,"_43",.use (.copy "(_40 as variant core::option::Option::Some)._0.0" .usize)),
  (81,"_44",.use (.copy "(_40 as variant core::option::Option::Some)._0.1" .other)),
  (81,"_49",.other "&(*(*_1)._2)"),(81,"_50",.use (.copy "_43" .usize)),(81,"_48",index "_49" "_50"),
  (82,"_47",.other "&(*_48)"),(82,"_45",.other "&(*_47).0"),(82,"_46",.other "&(*_47).1"),
  (82,"_53",.other "&(*(*_45)) with_metadata(read (*_45).metadata)"),
  (82,"_57",.use (.copy "_4" .usize)),(82,"_56",.use (.copy "(*(*_46))[copy _57]" .u32)),
  (82,"_55",.cast .usize (.move "_56" .u32)),(82,"_61",.use (.copy "_4" .usize)),
  (82,"_62",.binary (.add .panic) (.copy "_61" .usize) (.int .usize 1)),
  (82,"_60",.use (.move "_62" .usize)),(82,"_59",.use (.copy "(*(*_46))[copy _60]" .u32)),
  (82,"_58",.cast .usize (.move "_59" .u32)),
  (82,"_54",.construct "core::ops::range::Range<usize>" none [.move "_55" .usize,.move "_58" .usize]),
  (82,"_52",.call "core::slice::index::{impl core::ops::index::Index<I, Clause0_Output> for [T]}::index"
    [.move "_53" .other,.move "_54" .other]),
  (83,"_51",.other "&(*_52) with_metadata(read _52.metadata)"),
  (83,"_64",.other "&(*_51) with_metadata(read _51.metadata)"),
  (83,"_63",.call "core::slice::{[T]}::is_empty" [.move "_64" .other])]

private def records (t : Table) := writes t [
  (91,"_75",.other "&(*(*_1)._5)"),(91,"_76",.use (.copy "_43" .usize)),(91,"_74",index "_75" "_76"),
  (92,"_72",.use (.copy "(*_74).0" .other)),(92,"_73",.use (.copy "(*_74).1" .usize)),
  (92,"_78",.use (.copy "_51" .other)),
  (92,"_77",.call ("core::slice::iter::{impl core::iter::traits::collect::IntoIterator<&'a T, " ++
    "core::slice::iter::Iter<'a, T>> for &'a [T]}::into_iter") [.move "_78" .other]),
  (93,"_79",.use (.move "_77" .other)),(94,"_82",.other "&mut _79"),(94,"_81",.other "&two-phase-mut (*_82)"),
  (94,"_80",.call ("core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> " ++
    "for core::slice::iter::Iter<'a, T>}::next") [.move "_81" .other]),
  (97,"_83",.use (.copy "(_80 as variant core::option::Option::Some)._0" .other)),
  (97,"_84",.other "&mut _29"),(98,"_85",.other "&mut ((*_84) as variant core::option::Option::Some)._0"),
  (98,"_87",.other "&two-phase-mut (*_85)"),
  (98,"_86",.call "bald_resolve_occ::{bald_resolve_occ::Lookahead<'a, 'link>}::step" [.move "_87" .other]),
  (101,"_89",.use (.copy "(*_83).0" .u32)),(101,"_88",.cast .usize (.move "_89" .u32)),
  (101,"_92",.use (.copy "_88" .usize)),(101,"_93",.use (.copy "_73" .usize)),
  (101,"_94",.binary (.sub .panic) (.copy "_92" .usize) (.copy "_93" .usize)),
  (101,"_91",.use (.move "_94" .usize)),
  (101,"_90",.other "&(*_72)[copy _91]"),(101,"_100",.other "&(*_83)"),
  (101,"_99",.call "bald_resolve_occ::{bald_resolve_occ::Occ}::keyed" [.move "_100" .other])]

private def keyed (t : Table) := writes t [
  (103,"_103",.other "&(*_90)"),(103,"_104",relaxed),
  (103,"_102",atomic "load" [.move "_103" .other,.move "_104" .other]),
  (104,"_105",.use (.copy "_102" .u32)),(104,"_106",.use (.copy "_8" .u32)),
  (104,"_109",.other "&(*(*_1)._6)"),(104,"_108",deref "_109"),
  (105,"_107",.other "&(*_108) with_metadata(read _108.metadata)"),
  (105,"_112",.other "&(*(*_1)._7)"),(105,"_111",deref "_112"),
  (106,"_110",.other "&(*_111) with_metadata(read _111.metadata)"),
  (106,"_98",.call "bald_resolve_shards::keyed_local"
    [.move "_105" .u32,.move "_106" .u32,.move "_107" .other,.move "_110" .other])]

private def publish (t : Table) := writes t [
  (108,"_101",.other "&(*_83)"),
  (108,"_98",.call "bald_resolve_occ::{bald_resolve_occ::Occ}::local" [.move "_101" .other]),
  (110,"_114",.use (.copy "_98" .u32)),
  (110,"_113",.call "bald_resolve_shard_state::{bald_resolve_shard_state::ShardGlobalId}::from_u32"
    [.move "_114" .u32]),
  (111,"_116",.other "&(*_90)"),
  (111,"_119",.use (.copy "_113" .other)),(111,"_120",.use (.copy "_8" .u32)),
  (111,"_118",.call "bald_resolve_shard_state::{bald_resolve_shard_state::ShardGlobalId}::rebase"
    [.move "_119" .other,.move "_120" .u32]),
  (112,"_117",.call "bald_input_types::{bald_input_types::GlobalId}::get" [.move "_118" .other]),
  (113,"_121",relaxed),
  (113,"_115",atomic "store" [.move "_116" .other,.move "_117" .u32,.move "_121" .other])]

def checkFlow : IO Unit := do
  for (pc,test) in [(4,Test.variant "_14"),(17,.variant "_40"),(84,.value "move _63"),
      (95,.variant "_80"),(97,.variant "(*_84)"),(102,.value "copy _99")] do
    let some (some block) := fn_publish[pc]? | throw (IO.userError s!"missing bb{pc}")
    let .switch actual .. := block.exit | throw (IO.userError s!"missing switch at bb{pc}")
    unless actual == test do throw (IO.userError s!"unexpected test at bb{pc}")
  check "shard" fn_publish [["base","entries","next"]]
    [(0,"_8 =","base"),(1,"::into_iter","entries"),(3,"::next","next")] [] {stop := [3]}
  sequences "map entries" fn_publish 1 (fun b => [(4,arm (b 0) "Some" "None")])
    (fun b => if b 0 then ["rebase","next"] else ["files","enumerate","file"])
    [(211,"::rebase","rebase"),(3,"::next","next"),(12,"::iter","files"),
      (13,"::enumerate","enumerate"),(16,"::next","file")]
    {entry := 4,stop := [3,16]} [4]
  sequences "file range" fn_publish 2 (fun b => [(17,arm (b 0) "Some" "None"),(84,bit (b 1))])
    (fun b => if b 0 then ["file","range","empty"] ++
      (if b 1 then ["next"] else ["output","walk","record"]) else ["finish"])
    [(81,"::index","file"),(82,"::index","range"),(83,"::is_empty","empty"),
      (16,"::next","next"),(91,"::index","output"),(92,"::into_iter","walk"),
      (94,"::next","record"),(18,"::count","finish")]
    {entry := 17,stop := [16,18,94]} [17,84]
  sequences "file slot" fn_publish 3
    (fun b => [(95,arm (b 0) "Some" "None"),(97,arm (b 1) "Some" "*"),(102,bit (b 2))])
    (fun b => if b 0 then (if b 1 then ["ahead"] else []) ++ ["keyed"] ++
      (if b 2 then ["load","rank"] else ["local"]) ++
      ["id","rebase","get","write","region"] else ["file"])
    [(16,"::next","file"),(98,"::step","ahead"),(101,"::keyed","keyed"),
      (103,"::load","load"),
      (106,"::keyed_local","rank"),(108,"::local","local"),(110,"::from_u32","id"),
      (111,"::rebase","rebase"),(112,"::get","get"),(113,"::store","write"),(114,"::index","region")]
    {entry := 95,stop := [16,114]} [95,97,102]

def checkInputs : IO Unit := do
  rejectChanges data_fn_publish shard [
    (0,"_9",.use (.int .usize 0)),(0,"_8",.use (.int .u32 0)),
    (211,"_19",.other "&two-phase-mut _5"),(211,"_20",.use (.int .u32 0))]
  rejectChanges data_fn_publish files [
    (81,"_50",.use (.copy "_4" .usize)),(82,"_45",.other "&(*_47).1"),
    (82,"_57",.use (.copy "_43" .usize)),(82,"_61",.use (.copy "_43" .usize)),
    (82,"_62",.binary (.add .panic) (.copy "_61" .usize) (.int .usize 2)),
    (82,"_59",.use (.copy "(*(*_46))[copy _57]" .u32)),
    (82,"_54",.construct "core::ops::range::Range<usize>" none [.move "_58" .usize,.move "_55" .usize]),
    (83,"_64",.other "&(*_52) with_metadata(read _52.metadata)")]
  rejectChanges data_fn_publish records [
    (91,"_76",.use (.copy "_4" .usize)),(92,"_73",.use (.int .usize 0)),
    (92,"_78",.use (.copy "_53" .other)),(101,"_89",.use (.copy "(*_83).1" .u32)),
    (101,"_92",.use (.copy "_73" .usize)),
    (101,"_93",.use (.copy "_88" .usize)),
    (101,"_94",.binary (.add .panic) (.copy "_92" .usize) (.copy "_93" .usize)),
    (101,"_90",.other "&(*_72)[copy _88]"),(101,"_100",.other "&(*_90)")]
  rejectChanges data_fn_publish keyed [
    (103,"_103",.other "&(*_72)[copy _88]"),
    (103,"_102",atomic "store" [.move "_103" .other,.move "_104" .other]),
    (104,"_105",.use (.copy "_89" .u32)),(104,"_106",.use (.int .u32 0)),
    (104,"_109",.other "&(*(*_1)._7)"),(105,"_112",.other "&(*(*_1)._6)")]
  rejectChanges data_fn_publish publish [
    (108,"_101",.other "&(*_90)"),(110,"_114",.use (.copy "_89" .u32)),
    (111,"_116",.other "&(*_72)[copy _88]"),
    (111,"_120",.use (.copy "_98" .u32)),
    (113,"_115",atomic "store" [.move "_116" .other,.move "_98" .u32,.move "_121" .other])]

end ShardSlots

def main : IO Unit := do
  ShardSlots.checkFlow
  ShardSlots.checkInputs
  IO.println "Checked keyed slot reads, local loads and file ID publication."
