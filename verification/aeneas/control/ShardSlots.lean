import Decision
import Operands
import Control_bald_resolve_shards

/-! Shard resolution walks all records. Only the keyed branch can
read the temporary slot. Both branches rebase and write through the
same file pointer at the suffix index computed from the record. -/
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

private def shard (t : Table) := writes t [
  (0,"_3",.use (.move "_2.0" .other)),(0,"_4",.use (.copy "_3.0" .usize)),
  (0,"_5",.use (.move "_3.1.0.0.2" .other)),(0,"_9",.use (.copy "_4" .usize)),
  (0,"_8",.use (.copy "(*(*_1)._0)[copy _9]" .u32)),(0,"_12",.other "&two-phase-mut _5"),
  (0,"_11",.call "hashbrown#1::table::{hashbrown#1::table::HashTable<T, A>}::iter_mut" [.move "_12" .other]),
  (1,"_10",intoIter "_11"),(2,"_13",.use (.move "_10" .other)),
  (3,"_16",.other "&mut _13"),(3,"_15",.other "&two-phase-mut (*_16)"),
  (3,"_14",.call ("hashbrown#1::table::{impl core::iter::traits::iterator::Iterator<&'a mut T> " ++
    "for hashbrown#1::table::IterMut<'a, T>}::next") [.move "_15" .other]),
  (343,"_17",.use (.move "(_14 as variant core::option::Option::Some)._0" .other)),
  (343,"_19",.other "&two-phase-mut (*_17)"),(343,"_20",.use (.copy "_8" .u32)),
  (343,"_18",.call "bald_resolve_names::{bald_resolve_names::ShardEntry}::rebase"
    [.move "_19" .other,.move "_20" .u32])]

private def files (t : Table) := writes t [
  (14,"_41",.other "&(*(*_1)._1) with_metadata(read (*_1)._1.metadata)"),
  (14,"_40",.call "core::slice::{[T]}::iter" [.move "_41" .other]),
  (15,"_39",.call "core::iter::traits::iterator::Iterator::enumerate" [.move "_40" .other]),
  (16,"_38",intoIter "_39"),(17,"_42",.use (.move "_38" .other)),
  (18,"_45",.other "&mut _42"),(18,"_44",.other "&two-phase-mut (*_45)"),
  (18,"_43",.call ("core::iter::adapters::enumerate::{impl core::iter::traits::iterator::Iterator<" ++
    "(usize, Clause0_Item)> for core::iter::adapters::enumerate::Enumerate<I>}::next") [.move "_44" .other]),
  (79,"_46",.use (.copy "(_43 as variant core::option::Option::Some)._0.0" .usize)),
  (79,"_47",.use (.copy "(_43 as variant core::option::Option::Some)._0.1" .other)),
  (79,"_52",.other "&(*(*_1)._2)"),(79,"_53",.use (.copy "_46" .usize)),(79,"_51",index "_52" "_53"),
  (80,"_50",.other "&(*_51)"),(80,"_48",.other "&(*_50).0"),(80,"_49",.other "&(*_50).1"),
  (80,"_56",.other "&(*(*_48)) with_metadata(read (*_48).metadata)"),
  (80,"_60",.use (.copy "_4" .usize)),(80,"_59",.use (.copy "(*(*_49))[copy _60]" .u32)),
  (80,"_58",.cast .usize (.move "_59" .u32)),(80,"_64",.use (.copy "_4" .usize)),
  (80,"_65",.binary (.add .panic) (.copy "_64" .usize) (.int .usize 1)),
  (80,"_63",.use (.move "_65" .usize)),(80,"_62",.use (.copy "(*(*_49))[copy _63]" .u32)),
  (80,"_61",.cast .usize (.move "_62" .u32)),
  (80,"_57",.construct "core::ops::range::Range<usize>" none [.move "_58" .usize,.move "_61" .usize]),
  (80,"_55",.call "core::slice::index::{impl core::ops::index::Index<I, Clause0_Output> for [T]}::index"
    [.move "_56" .other,.move "_57" .other]),
  (81,"_54",.other "&(*_55) with_metadata(read _55.metadata)"),
  (81,"_67",.other "&(*_54) with_metadata(read _54.metadata)"),
  (81,"_66",.call "core::slice::{[T]}::is_empty" [.move "_67" .other])]

private def records (t : Table) := writes t [
  (89,"_78",.other "&(*(*_1)._5)"),(89,"_79",.use (.copy "_46" .usize)),(89,"_77",index "_78" "_79"),
  (90,"_75",.use (.copy "(*_77).0" .other)),(90,"_76",.use (.copy "(*_77).1" .usize)),
  (90,"_81",.use (.copy "_54" .other)),
  (90,"_80",.call ("core::slice::iter::{impl core::iter::traits::collect::IntoIterator<&'a T, " ++
    "core::slice::iter::Iter<'a, T>> for &'a [T]}::into_iter") [.move "_81" .other]),
  (91,"_82",.use (.move "_80" .other)),(92,"_85",.other "&mut _82"),(92,"_84",.other "&two-phase-mut (*_85)"),
  (92,"_83",.call ("core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> " ++
    "for core::slice::iter::Iter<'a, T>}::next") [.move "_84" .other]),
  (95,"_86",.use (.copy "(_83 as variant core::option::Option::Some)._0" .other)),
  (95,"_87",.other "&mut _32"),(96,"_88",.other "&mut ((*_87) as variant core::option::Option::Some)._0"),
  (96,"_90",.other "&two-phase-mut (*_88)"),
  (96,"_89",.call "bald_resolve_occ::{bald_resolve_occ::Lookahead<'a, 'link>}::step" [.move "_90" .other]),
  (99,"_92",.use (.copy "(*_86).0" .u32)),(99,"_91",.cast .usize (.move "_92" .u32)),
  (99,"_94",.use (.copy "_91" .usize)),(99,"_93",.other "&(*(*(*_47)).symbols)[copy _94]"),
  (99,"_96",.use (.copy "_91" .usize)),(99,"_97",.use (.copy "_76" .usize)),
  (99,"_98",.binary (.sub .panic) (.copy "_96" .usize) (.copy "_97" .usize)),
  (99,"_95",.use (.move "_98" .usize)),(99,"_104",.other "&(*_86)"),
  (99,"_103",.call "bald_resolve_occ::{bald_resolve_occ::Occ}::keyed" [.move "_104" .other])]

private def keyed (t : Table) := writes t [
  (101,"_109",.use (.copy "_75" .other)),
  (101,"_108",.call "bald_parallel_write::{bald_parallel_write::SharedMut<'a, T>}::as_mut_ptr" [.move "_109" .other]),
  (102,"_110",.use (.copy "_95" .usize)),
  (102,"_107",.call "core::ptr::mut_ptr::{*mut T}::add" [.move "_108" .other,.move "_110" .usize]),
  (103,"_106",.call "core::ptr::mut_ptr::{*mut T}::read" [.move "_107" .other]),
  (104,"_111",.use (.copy "_106" .u32)),(104,"_112",.use (.copy "_8" .u32)),
  (104,"_115",.other "&(*(*_1)._6)"),(104,"_114",deref "_115"),
  (105,"_113",.other "&(*_114) with_metadata(read _114.metadata)"),
  (105,"_118",.other "&(*(*_1)._7)"),(105,"_117",deref "_118"),
  (106,"_116",.other "&(*_117) with_metadata(read _117.metadata)"),
  (106,"_102",.call "bald_resolve_shards::keyed_local"
    [.move "_111" .u32,.move "_112" .u32,.move "_113" .other,.move "_116" .other])]

private def publish (t : Table) := writes t [
  (108,"_105",.other "&(*_86)"),
  (108,"_102",.call "bald_resolve_occ::{bald_resolve_occ::Occ}::local" [.move "_105" .other]),
  (110,"_120",.use (.copy "_102" .u32)),
  (110,"_119",.call "bald_resolve_shard_state::{bald_resolve_shard_state::ShardGlobalId}::from_u32"
    [.move "_120" .u32]),
  (111,"_122",.other "&_75"),(111,"_123",.use (.copy "_95" .usize)),
  (111,"_126",.use (.copy "_119" .other)),(111,"_127",.use (.copy "_8" .u32)),
  (111,"_125",.call "bald_resolve_shard_state::{bald_resolve_shard_state::ShardGlobalId}::rebase"
    [.move "_126" .other,.move "_127" .u32]),
  (112,"_124",.call "bald_input_types::{bald_input_types::GlobalId}::get" [.move "_125" .other]),
  (113,"_121",.call "bald_parallel_write::{bald_parallel_write::SharedMut<'a, T>}::write"
    [.move "_122" .other,.move "_123" .usize,.move "_124" .u32])]

def checkFlow : IO Unit := do
  for (pc,test) in [(4,Test.variant "_14"),(19,.variant "_43"),(82,.value "move _66"),
      (93,.variant "_83"),(95,.variant "(*_87)"),(100,.value "copy _103")] do
    let some (some block) := fn_publish[pc]? | throw (IO.userError s!"missing bb{pc}")
    let .switch actual .. := block.exit | throw (IO.userError s!"missing switch at bb{pc}")
    unless actual == test do throw (IO.userError s!"unexpected test at bb{pc}")
  check "shard" fn_publish [["base","entries","next"]]
    [(0,"_8 =","base"),(1,"::into_iter","entries"),(3,"::next","next")] [] {stop := [3]}
  sequences "map entries" fn_publish 1 (fun b => [(4,arm (b 0) "Some" "None")])
    (fun b => if b 0 then ["rebase","next"] else ["files","enumerate","file"])
    [(343,"::rebase","rebase"),(3,"::next","next"),(14,"::iter","files"),
      (15,"::enumerate","enumerate"),(18,"::next","file")]
    {entry := 4,stop := [3,18]} [4]
  sequences "file range" fn_publish 2 (fun b => [(19,arm (b 0) "Some" "None"),(82,bit (b 1))])
    (fun b => if b 0 then ["file","range","empty"] ++
      (if b 1 then ["next"] else ["output","walk","record"]) else ["finish"])
    [(79,"::index","file"),(80,"::index","range"),(81,"::is_empty","empty"),
      (18,"::next","next"),(89,"::index","output"),(90,"::into_iter","walk"),
      (92,"::next","record"),(20,"::count","finish")]
    {entry := 19,stop := [18,20,92]} [19,82]
  sequences "file slot" fn_publish 3
    (fun b => [(93,arm (b 0) "Some" "None"),(95,arm (b 1) "Some" "*"),(100,bit (b 2))])
    (fun b => if b 0 then (if b 1 then ["ahead"] else []) ++ ["keyed"] ++
      (if b 2 then ["ptr","offset","load","rank"] else ["local"]) ++
      ["id","rebase","get","write","region"] else ["file"])
    [(18,"::next","file"),(96,"::step","ahead"),(99,"::keyed","keyed"),
      (101,"::as_mut_ptr","ptr"),(102,"::add","offset"),(103,"::read","load"),
      (106,"::keyed_local","rank"),(108,"::local","local"),(110,"::from_u32","id"),
      (111,"::rebase","rebase"),(112,"::get","get"),(113,"::write","write"),(114,"::index","region")]
    {entry := 93,stop := [18,114]} [93,95,100]

def checkInputs : IO Unit := do
  rejectChanges data_fn_publish shard [
    (0,"_9",.use (.int .usize 0)),(0,"_8",.use (.int .u32 0)),
    (343,"_19",.other "&two-phase-mut _5"),(343,"_20",.use (.int .u32 0))]
  rejectChanges data_fn_publish files [
    (79,"_53",.use (.copy "_4" .usize)),(80,"_48",.other "&(*_50).1"),
    (80,"_60",.use (.copy "_46" .usize)),(80,"_64",.use (.copy "_46" .usize)),
    (80,"_65",.binary (.add .panic) (.copy "_64" .usize) (.int .usize 2)),
    (80,"_62",.use (.copy "(*(*_49))[copy _60]" .u32)),
    (80,"_57",.construct "core::ops::range::Range<usize>" none [.move "_61" .usize,.move "_58" .usize]),
    (81,"_67",.other "&(*_55) with_metadata(read _55.metadata)")]
  rejectChanges data_fn_publish records [
    (89,"_79",.use (.copy "_4" .usize)),(90,"_76",.use (.int .usize 0)),
    (90,"_81",.use (.copy "_56" .other)),(99,"_92",.use (.copy "(*_86).1" .u32)),
    (99,"_94",.use (.copy "_76" .usize)),(99,"_96",.use (.copy "_76" .usize)),
    (99,"_97",.use (.copy "_91" .usize)),
    (99,"_98",.binary (.add .panic) (.copy "_96" .usize) (.copy "_97" .usize)),
    (99,"_104",.other "&(*_93)")]
  rejectChanges data_fn_publish keyed [
    (101,"_109",.use (.copy "_54" .other)),(102,"_110",.use (.copy "_91" .usize)),
    (103,"_106",.call "core::ptr::mut_ptr::{*mut T}::read" [.move "_108" .other]),
    (104,"_111",.use (.copy "_92" .u32)),(104,"_112",.use (.int .u32 0)),
    (104,"_115",.other "&(*(*_1)._7)"),(105,"_118",.other "&(*(*_1)._6)")]
  rejectChanges data_fn_publish publish [
    (108,"_105",.other "&(*_93)"),(110,"_120",.use (.copy "_92" .u32)),
    (111,"_122",.other "&_54"),(111,"_123",.use (.copy "_91" .usize)),
    (111,"_127",.use (.copy "_102" .u32)),
    (113,"_121",.call "bald_parallel_write::{bald_parallel_write::SharedMut<'a, T>}::write"
      [.move "_122" .other,.move "_123" .usize,.move "_102" .u32])]

end ShardSlots

def main : IO Unit := do
  ShardSlots.checkFlow
  ShardSlots.checkInputs
  IO.println "Checked keyed slot reads, local loads and file ID publication."
