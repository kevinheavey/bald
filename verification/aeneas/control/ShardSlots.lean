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
  (345,"_17",.use (.move "(_14 as variant core::option::Option::Some)._0" .other)),
  (345,"_19",.other "&two-phase-mut (*_17)"),(345,"_20",.use (.copy "_8" .u32)),
  (345,"_18",.call "bald_resolve_names::{bald_resolve_names::ShardEntry}::rebase"
    [.move "_19" .other,.move "_20" .u32])]

private def files (t : Table) := writes t [
  (15,"_43",.other "&(*(*_1)._1) with_metadata(read (*_1)._1.metadata)"),
  (15,"_42",.call "core::slice::{[T]}::iter" [.move "_43" .other]),
  (16,"_41",.call "core::iter::traits::iterator::Iterator::enumerate" [.move "_42" .other]),
  (17,"_40",intoIter "_41"),(18,"_44",.use (.move "_40" .other)),
  (19,"_47",.other "&mut _44"),(19,"_46",.other "&two-phase-mut (*_47)"),
  (19,"_45",.call ("core::iter::adapters::enumerate::{impl core::iter::traits::iterator::Iterator<" ++
    "(usize, Clause0_Item)> for core::iter::adapters::enumerate::Enumerate<I>}::next") [.move "_46" .other]),
  (79,"_48",.use (.copy "(_45 as variant core::option::Option::Some)._0.0" .usize)),
  (79,"_49",.use (.copy "(_45 as variant core::option::Option::Some)._0.1" .other)),
  (79,"_54",.other "&(*(*_1)._2)"),(79,"_55",.use (.copy "_48" .usize)),(79,"_53",index "_54" "_55"),
  (80,"_52",.other "&(*_53)"),(80,"_50",.other "&(*_52).0"),(80,"_51",.other "&(*_52).1"),
  (80,"_58",.other "&(*(*_50)) with_metadata(read (*_50).metadata)"),
  (80,"_62",.use (.copy "_4" .usize)),(80,"_61",.use (.copy "(*(*_51))[copy _62]" .u32)),
  (80,"_60",.cast .usize (.move "_61" .u32)),(80,"_66",.use (.copy "_4" .usize)),
  (80,"_67",.binary (.add .panic) (.copy "_66" .usize) (.int .usize 1)),
  (80,"_65",.use (.move "_67" .usize)),(80,"_64",.use (.copy "(*(*_51))[copy _65]" .u32)),
  (80,"_63",.cast .usize (.move "_64" .u32)),
  (80,"_59",.construct "core::ops::range::Range<usize>" none [.move "_60" .usize,.move "_63" .usize]),
  (80,"_57",.call "core::slice::index::{impl core::ops::index::Index<I, Clause0_Output> for [T]}::index"
    [.move "_58" .other,.move "_59" .other]),
  (81,"_56",.other "&(*_57) with_metadata(read _57.metadata)"),
  (81,"_69",.other "&(*_56) with_metadata(read _56.metadata)"),
  (81,"_68",.call "core::slice::{[T]}::is_empty" [.move "_69" .other])]

private def records (t : Table) := writes t [
  (89,"_80",.other "&(*(*_1)._5)"),(89,"_81",.use (.copy "_48" .usize)),(89,"_79",index "_80" "_81"),
  (90,"_77",.use (.copy "(*_79).0" .other)),(90,"_78",.use (.copy "(*_79).1" .usize)),
  (90,"_83",.use (.copy "_56" .other)),
  (90,"_82",.call ("core::slice::iter::{impl core::iter::traits::collect::IntoIterator<&'a T, " ++
    "core::slice::iter::Iter<'a, T>> for &'a [T]}::into_iter") [.move "_83" .other]),
  (91,"_84",.use (.move "_82" .other)),(92,"_87",.other "&mut _84"),(92,"_86",.other "&two-phase-mut (*_87)"),
  (92,"_85",.call ("core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> " ++
    "for core::slice::iter::Iter<'a, T>}::next") [.move "_86" .other]),
  (95,"_88",.use (.copy "(_85 as variant core::option::Option::Some)._0" .other)),
  (95,"_89",.other "&mut _34"),(96,"_90",.other "&mut ((*_89) as variant core::option::Option::Some)._0"),
  (96,"_92",.other "&two-phase-mut (*_90)"),
  (96,"_91",.call "bald_resolve_occ::{bald_resolve_occ::Lookahead<'a, 'link>}::step" [.move "_92" .other]),
  (99,"_94",.use (.copy "(*_88).0" .u32)),(99,"_93",.cast .usize (.move "_94" .u32)),
  (99,"_96",.use (.copy "_93" .usize)),(99,"_95",.other "&(*(*(*_49)).symbols)[copy _96]"),
  (99,"_98",.use (.copy "_93" .usize)),(99,"_99",.use (.copy "_78" .usize)),
  (99,"_100",.binary (.sub .panic) (.copy "_98" .usize) (.copy "_99" .usize)),
  (99,"_97",.use (.move "_100" .usize)),(99,"_106",.other "&(*_88)"),
  (99,"_105",.call "bald_resolve_occ::{bald_resolve_occ::Occ}::keyed" [.move "_106" .other])]

private def keyed (t : Table) := writes t [
  (101,"_111",.use (.copy "_77" .other)),
  (101,"_110",.call "bald_parallel_write::{bald_parallel_write::SharedMut<'a, T>}::as_mut_ptr" [.move "_111" .other]),
  (102,"_112",.use (.copy "_97" .usize)),
  (102,"_109",.call "core::ptr::mut_ptr::{*mut T}::add" [.move "_110" .other,.move "_112" .usize]),
  (103,"_108",.call "core::ptr::mut_ptr::{*mut T}::read" [.move "_109" .other]),
  (104,"_113",.use (.copy "_108" .u32)),(104,"_114",.use (.copy "_8" .u32)),
  (104,"_117",.other "&(*(*_1)._6)"),(104,"_116",deref "_117"),
  (105,"_115",.other "&(*_116) with_metadata(read _116.metadata)"),
  (105,"_120",.other "&(*(*_1)._7)"),(105,"_119",deref "_120"),
  (106,"_118",.other "&(*_119) with_metadata(read _119.metadata)"),
  (106,"_104",.call "bald_resolve_shards::keyed_local"
    [.move "_113" .u32,.move "_114" .u32,.move "_115" .other,.move "_118" .other])]

private def publish (t : Table) := writes t [
  (108,"_107",.other "&(*_88)"),
  (108,"_104",.call "bald_resolve_occ::{bald_resolve_occ::Occ}::local" [.move "_107" .other]),
  (110,"_122",.use (.copy "_104" .u32)),
  (110,"_121",.call "bald_resolve_shard_state::{bald_resolve_shard_state::ShardGlobalId}::from_u32"
    [.move "_122" .u32]),
  (111,"_124",.other "&_77"),(111,"_125",.use (.copy "_97" .usize)),
  (111,"_128",.use (.copy "_121" .other)),(111,"_129",.use (.copy "_8" .u32)),
  (111,"_127",.call "bald_resolve_shard_state::{bald_resolve_shard_state::ShardGlobalId}::rebase"
    [.move "_128" .other,.move "_129" .u32]),
  (112,"_126",.call "bald_input_types::{bald_input_types::GlobalId}::get" [.move "_127" .other]),
  (113,"_123",.call "bald_parallel_write::{bald_parallel_write::SharedMut<'a, T>}::write"
    [.move "_124" .other,.move "_125" .usize,.move "_126" .u32])]

def checkFlow : IO Unit := do
  for (pc,test) in [(4,Test.variant "_14"),(20,.variant "_45"),(82,.value "move _68"),
      (93,.variant "_85"),(95,.variant "(*_89)"),(100,.value "copy _105")] do
    let some (some block) := fn_publish[pc]? | throw (IO.userError s!"missing bb{pc}")
    let .switch actual .. := block.exit | throw (IO.userError s!"missing switch at bb{pc}")
    unless actual == test do throw (IO.userError s!"unexpected test at bb{pc}")
  check "shard" fn_publish [["base","entries","next"]]
    [(0,"_8 =","base"),(1,"::into_iter","entries"),(3,"::next","next")] [] {stop := [3]}
  sequences "map entries" fn_publish 1 (fun b => [(4,arm (b 0) "Some" "None")])
    (fun b => if b 0 then ["rebase","next"] else ["files","enumerate","file"])
    [(345,"::rebase","rebase"),(3,"::next","next"),(15,"::iter","files"),
      (16,"::enumerate","enumerate"),(19,"::next","file")]
    {entry := 4,stop := [3,19]} [4]
  sequences "file range" fn_publish 2 (fun b => [(20,arm (b 0) "Some" "None"),(82,bit (b 1))])
    (fun b => if b 0 then ["file","range","empty"] ++
      (if b 1 then ["next"] else ["output","walk","record"]) else ["finish"])
    [(79,"::index","file"),(80,"::index","range"),(81,"::is_empty","empty"),
      (19,"::next","next"),(89,"::index","output"),(90,"::into_iter","walk"),
      (92,"::next","record"),(21,"_442 =","finish")]
    {entry := 20,stop := [19,21,92]} [20,82]
  sequences "file slot" fn_publish 3
    (fun b => [(93,arm (b 0) "Some" "None"),(95,arm (b 1) "Some" "*"),(100,bit (b 2))])
    (fun b => if b 0 then (if b 1 then ["ahead"] else []) ++ ["keyed"] ++
      (if b 2 then ["ptr","offset","load","rank"] else ["local"]) ++
      ["id","rebase","get","write","region"] else ["file"])
    [(19,"::next","file"),(96,"::step","ahead"),(99,"::keyed","keyed"),
      (101,"::as_mut_ptr","ptr"),(102,"::add","offset"),(103,"::read","load"),
      (106,"::keyed_local","rank"),(108,"::local","local"),(110,"::from_u32","id"),
      (111,"::rebase","rebase"),(112,"::get","get"),(113,"::write","write"),(114,"::index","region")]
    {entry := 93,stop := [19,114]} [93,95,100]

def checkInputs : IO Unit := do
  rejectChanges data_fn_publish shard [
    (0,"_9",.use (.int .usize 0)),(0,"_8",.use (.int .u32 0)),
    (345,"_19",.other "&two-phase-mut _5"),(345,"_20",.use (.int .u32 0))]
  rejectChanges data_fn_publish files [
    (79,"_55",.use (.copy "_4" .usize)),(80,"_50",.other "&(*_52).1"),
    (80,"_62",.use (.copy "_48" .usize)),(80,"_66",.use (.copy "_48" .usize)),
    (80,"_67",.binary (.add .panic) (.copy "_66" .usize) (.int .usize 2)),
    (80,"_64",.use (.copy "(*(*_51))[copy _62]" .u32)),
    (80,"_59",.construct "core::ops::range::Range<usize>" none [.move "_63" .usize,.move "_60" .usize]),
    (81,"_69",.other "&(*_57) with_metadata(read _57.metadata)")]
  rejectChanges data_fn_publish records [
    (89,"_81",.use (.copy "_4" .usize)),(90,"_78",.use (.int .usize 0)),
    (90,"_83",.use (.copy "_58" .other)),(99,"_94",.use (.copy "(*_88).1" .u32)),
    (99,"_96",.use (.copy "_78" .usize)),(99,"_98",.use (.copy "_78" .usize)),
    (99,"_99",.use (.copy "_93" .usize)),
    (99,"_100",.binary (.add .panic) (.copy "_98" .usize) (.copy "_99" .usize)),
    (99,"_106",.other "&(*_95)")]
  rejectChanges data_fn_publish keyed [
    (101,"_111",.use (.copy "_56" .other)),(102,"_112",.use (.copy "_93" .usize)),
    (103,"_108",.call "core::ptr::mut_ptr::{*mut T}::read" [.move "_110" .other]),
    (104,"_113",.use (.copy "_94" .u32)),(104,"_114",.use (.int .u32 0)),
    (104,"_117",.other "&(*(*_1)._7)"),(105,"_120",.other "&(*(*_1)._6)")]
  rejectChanges data_fn_publish publish [
    (108,"_107",.other "&(*_95)"),(110,"_122",.use (.copy "_94" .u32)),
    (111,"_124",.other "&_56"),(111,"_125",.use (.copy "_93" .usize)),
    (111,"_129",.use (.copy "_104" .u32)),
    (113,"_123",.call "bald_parallel_write::{bald_parallel_write::SharedMut<'a, T>}::write"
      [.move "_124" .other,.move "_125" .usize,.move "_104" .u32])]

end ShardSlots

def main : IO Unit := do
  ShardSlots.checkFlow
  ShardSlots.checkInputs
  IO.println "Checked keyed slot reads, local loads and file ID publication."
