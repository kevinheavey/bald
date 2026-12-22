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
  (341,"_17",.use (.move "(_14 as variant core::option::Option::Some)._0" .other)),
  (341,"_19",.other "&two-phase-mut (*_17)"),(341,"_20",.use (.copy "_8" .u32)),
  (341,"_18",.call "bald_resolve_names::{bald_resolve_names::ShardEntry}::rebase"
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
  (99,"_97",.use (.copy "_91" .usize)),(99,"_98",.use (.copy "_76" .usize)),
  (99,"_99",.binary (.sub .panic) (.copy "_97" .usize) (.copy "_98" .usize)),
  (99,"_96",.use (.move "_99" .usize)),
  (99,"_95",.other "&(*_75)[copy _96]"),(99,"_105",.other "&(*_86)"),
  (99,"_104",.call "bald_resolve_occ::{bald_resolve_occ::Occ}::keyed" [.move "_105" .other])]

private def keyed (t : Table) := writes t [
  (101,"_108",.other "&(*_95)"),(101,"_109",relaxed),
  (101,"_107",atomic "load" [.move "_108" .other,.move "_109" .other]),
  (102,"_110",.use (.copy "_107" .u32)),(102,"_111",.use (.copy "_8" .u32)),
  (102,"_114",.other "&(*(*_1)._6)"),(102,"_113",deref "_114"),
  (103,"_112",.other "&(*_113) with_metadata(read _113.metadata)"),
  (103,"_117",.other "&(*(*_1)._7)"),(103,"_116",deref "_117"),
  (104,"_115",.other "&(*_116) with_metadata(read _116.metadata)"),
  (104,"_103",.call "bald_resolve_shards::keyed_local"
    [.move "_110" .u32,.move "_111" .u32,.move "_112" .other,.move "_115" .other])]

private def publish (t : Table) := writes t [
  (106,"_106",.other "&(*_86)"),
  (106,"_103",.call "bald_resolve_occ::{bald_resolve_occ::Occ}::local" [.move "_106" .other]),
  (108,"_119",.use (.copy "_103" .u32)),
  (108,"_118",.call "bald_resolve_shard_state::{bald_resolve_shard_state::ShardGlobalId}::from_u32"
    [.move "_119" .u32]),
  (109,"_121",.other "&(*_95)"),
  (109,"_124",.use (.copy "_118" .other)),(109,"_125",.use (.copy "_8" .u32)),
  (109,"_123",.call "bald_resolve_shard_state::{bald_resolve_shard_state::ShardGlobalId}::rebase"
    [.move "_124" .other,.move "_125" .u32]),
  (110,"_122",.call "bald_input_types::{bald_input_types::GlobalId}::get" [.move "_123" .other]),
  (111,"_126",relaxed),
  (111,"_120",atomic "store" [.move "_121" .other,.move "_122" .u32,.move "_126" .other])]

def checkFlow : IO Unit := do
  for (pc,test) in [(4,Test.variant "_14"),(19,.variant "_43"),(82,.value "move _66"),
      (93,.variant "_83"),(95,.variant "(*_87)"),(100,.value "copy _104")] do
    let some (some block) := fn_publish[pc]? | throw (IO.userError s!"missing bb{pc}")
    let .switch actual .. := block.exit | throw (IO.userError s!"missing switch at bb{pc}")
    unless actual == test do throw (IO.userError s!"unexpected test at bb{pc}")
  check "shard" fn_publish [["base","entries","next"]]
    [(0,"_8 =","base"),(1,"::into_iter","entries"),(3,"::next","next")] [] {stop := [3]}
  sequences "map entries" fn_publish 1 (fun b => [(4,arm (b 0) "Some" "None")])
    (fun b => if b 0 then ["rebase","next"] else ["files","enumerate","file"])
    [(341,"::rebase","rebase"),(3,"::next","next"),(14,"::iter","files"),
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
      (if b 2 then ["load","rank"] else ["local"]) ++
      ["id","rebase","get","write","region"] else ["file"])
    [(18,"::next","file"),(96,"::step","ahead"),(99,"::keyed","keyed"),
      (101,"::load","load"),
      (104,"::keyed_local","rank"),(106,"::local","local"),(108,"::from_u32","id"),
      (109,"::rebase","rebase"),(110,"::get","get"),(111,"::store","write"),(112,"::index","region")]
    {entry := 93,stop := [18,112]} [93,95,100]

def checkInputs : IO Unit := do
  rejectChanges data_fn_publish shard [
    (0,"_9",.use (.int .usize 0)),(0,"_8",.use (.int .u32 0)),
    (341,"_19",.other "&two-phase-mut _5"),(341,"_20",.use (.int .u32 0))]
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
    (99,"_94",.use (.copy "_76" .usize)),(99,"_97",.use (.copy "_76" .usize)),
    (99,"_98",.use (.copy "_91" .usize)),
    (99,"_99",.binary (.add .panic) (.copy "_97" .usize) (.copy "_98" .usize)),
    (99,"_95",.other "&(*_75)[copy _91]"),(99,"_105",.other "&(*_93)")]
  rejectChanges data_fn_publish keyed [
    (101,"_108",.other "&(*_75)[copy _91]"),
    (101,"_107",atomic "store" [.move "_108" .other,.move "_109" .other]),
    (102,"_110",.use (.copy "_92" .u32)),(102,"_111",.use (.int .u32 0)),
    (102,"_114",.other "&(*(*_1)._7)"),(103,"_117",.other "&(*(*_1)._6)")]
  rejectChanges data_fn_publish publish [
    (106,"_106",.other "&(*_93)"),(108,"_119",.use (.copy "_92" .u32)),
    (109,"_121",.other "&(*_75)[copy _91]"),
    (109,"_125",.use (.copy "_103" .u32)),
    (111,"_120",atomic "store" [.move "_121" .other,.move "_103" .u32,.move "_126" .other])]

end ShardSlots

def main : IO Unit := do
  ShardSlots.checkFlow
  ShardSlots.checkInputs
  IO.println "Checked keyed slot reads, local loads and file ID publication."
