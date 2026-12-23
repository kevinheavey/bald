import Decision
import Operands
import Control_bald_resolve_shards

/-! Follow a shard worker from its bitmap ranges to the unkeyed
occurrences. Prefetches can touch later files even when this file
is skipped. Only the masked-in range reaches the hash table walk. -/
open Aeneas.Control Aeneas.Control.Data Observe Control_bald_resolve_shards
namespace ShardWorker

private def index (v i : String) :=
  Rhs.call ("alloc::vec::{impl core::ops::index::Index<I, Clause0_Output> " ++
    "for alloc::vec::Vec<T>}::index") [.move v .other,.move i .usize]

private def range (a b : Arg) :=
  Rhs.construct "core::ops::range::Range<usize>" none [a,b]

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
  (63,"_13",.use (.copy "(_10 as variant core::option::Option::Some)._0.0" .usize)),
  (63,"_14",.use (.move "(_10 as variant core::option::Option::Some)._0.1" .other)),
  (63,"_15",.use (.move "(_10 as variant core::option::Option::Some)._0.2" .other)),
  (63,"_17",.other "&(*(*_1)._0) with_metadata(read (*_1)._0.metadata)"),
  (63,"_18",.use (.copy "_13" .usize)),
  (63,"_19",.other "&two-phase-mut (*_14) with_metadata(read _14.metadata)"),
  (63,"_20",.other "&two-phase-mut (*_15) with_metadata(read _15.metadata)"),
  (63,"_21",.use (.copy "_6" .u32)),
  (63,"_16",.call "bald_resolve_names::number_range" [.move "_17" .other,.move "_18" .usize,
    .move "_19" .other,.move "_20" .other,.move "_21" .u32]),
  (64,"_6",.use (.move "_16" .u32))]

private def walk (t : Table) := writes t [
  (8,"_26",.call "hashbrown#1::table::{hashbrown#1::table::HashTable<T, A>}::with_capacity_in"
    [.move "_27" .usize,.move "_28" .other]),
  (9,"_30",.use (.int .u32 0)),(9,"_31",.call "bald_parallel_write::prefetch_ahead" []),
  (10,"_35",.other "&(*(*_1)._3) with_metadata(read (*_1)._3.metadata)"),
  (10,"_34",.call "core::slice::{[T]}::len" [.move "_35" .other]),
  (11,"_33",range (.int .usize 0) (.move "_34" .usize)),
  (11,"_32",.call ("core::iter::traits::collect::{impl core::iter::traits::collect::IntoIterator" ++
    "<Clause0_Item, I> for I}::into_iter") [.move "_33" .other]),
  (12,"_36",.use (.move "_32" .other)),(13,"_39",.other "&mut _36"),
  (13,"_38",.other "&two-phase-mut (*_39)"),
  (13,"_37",.call ("core::iter::range::{impl core::iter::traits::iterator::Iterator<A> " ++
    "for core::ops::range::Range<A>}::next") [.move "_38" .other]),
  (23,"_40",.use (.copy "(_37 as variant core::option::Option::Some)._0" .usize)),
  (23,"_41",.use (.copy "_31" .bool)),(39,"_75",.other "&(*(*_1)._5)"),
  (39,"_76",.use (.copy "_40" .usize)),(39,"_74",index "_75" "_76"),
  (40,"_73",.use (.copy "(*_74)" .u16)),(40,"_78",.use (.copy "_4" .usize)),
  (40,"_77",.binary (.shl .panic) (.int .u16 1) (.move "_78" .usize)),
  (40,"_72",.binary .and (.move "_73" .u16) (.move "_77" .u16)),
  (40,"_71",.binary .eq (.move "_72" .u16) (.int .u16 0)),
  (42,"_83",.other "&(*(*_1)._4)"),(42,"_84",.use (.copy "_40" .usize)),(42,"_82",index "_83" "_84"),
  (43,"_81",.other "&(*_82)"),(43,"_79",.other "&(*_81).0"),(43,"_80",.other "&(*_81).1"),
  (43,"_88",.other "&(*(*_79)) with_metadata(read (*_79).metadata)"),
  (43,"_92",.use (.copy "_4" .usize)),(43,"_91",.use (.copy "(*(*_80))[copy _92]" .u32)),
  (43,"_90",.cast .usize (.move "_91" .u32)),(43,"_96",.use (.copy "_4" .usize)),
  (43,"_97",.binary (.add .panic) (.copy "_96" .usize) (.int .usize 1)),
  (43,"_95",.use (.move "_97" .usize)),(43,"_94",.use (.copy "(*(*_80))[copy _95]" .u32)),
  (43,"_93",.cast .usize (.move "_94" .u32)),(43,"_89",range (.move "_90" .usize) (.move "_93" .usize)),
  (43,"_87",.call "core::slice::index::{impl core::ops::index::Index<I, Clause0_Output> for [T]}::index"
    [.move "_88" .other,.move "_89" .other]),
  (44,"_86",.other "&(*_87) with_metadata(read _87.metadata)"),
  (44,"_85",.call ("core::slice::iter::{impl core::iter::traits::collect::IntoIterator<&'a T, " ++
    "core::slice::iter::Iter<'a, T>> for &'a [T]}::into_iter") [.move "_86" .other]),
  (45,"_98",.use (.move "_85" .other)),(46,"_101",.other "&mut _98"),
  (46,"_100",.other "&two-phase-mut (*_101)"),
  (46,"_99",.call ("core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> " ++
    "for core::slice::iter::Iter<'a, T>}::next") [.move "_100" .other])]

private def capture (t : Table) (pc : Nat) (lhs stem : String) (args : List Arg) :=
  match at? t pc lhs with
  | some (.construct ty none xs) => ty.startsWith stem && xs == args
  | _ => false

private def intern (t : Table) :=
  let nested := "bald_resolve_shards::resolve_mid_exclusions::{closure#5}::{closure#"
  capture t 52 "_109" "()<usize, &" [.move "_110" .usize,.move "_111" .other] &&
  (match at? t 52 "_107" with
   | some (.call name args) =>
       name.contains " for bald_resolve_shards::resolve_mid_exclusions::{closure#4}<" &&
       name.endsWith "::call" && args == [.move "_108" .other,.move "_109" .other]
   | _ => false) &&
  capture t 53 "_120" (nested ++ "1}<") [.move "_121" .other,.move "_122" .other] &&
  capture t 53 "_123" (nested ++ "2}<") [] &&
  capture t 54 "_124" (nested ++ "3}<") [.move "_125" .other,.move "_126" .other,
    .move "_127" .other,.move "_128" .other] &&
  writes t [
    (49,"_102",.use (.copy "(_99 as variant core::option::Option::Some)._0" .other)),
    (49,"_104",.other "&(*_102)"),
    (49,"_103",.call "bald_resolve_occ::{bald_resolve_occ::Occ}::keyed" [.move "_104" .other]),
    (52,"_108",.other "&(*(*_1)._6)"),(52,"_110",.use (.copy "_40" .usize)),
    (52,"_111",.other "&(*_102)"),(53,"_105",.use (.copy "_107.0" .u64)),
    (53,"_106",.use (.copy "_107.1" .u32)),(53,"_118",.other "&two-phase-mut _26"),
    (53,"_119",.use (.copy "_105" .u64)),(53,"_121",.other "&_105"),(53,"_122",.other "&_106"),
    (53,"_117",.call "hashbrown#1::table::{hashbrown#1::table::HashTable<T, A>}::entry"
      [.move "_118" .other,.move "_119" .u64,.move "_120" .other,.move "_123" .other]),
    (54,"_125",.other "&_6"),(54,"_126",.other "&mut _30"),(54,"_127",.other "&_105"),
    (54,"_128",.other "&_106"),
    (54,"_116",.call "hashbrown#1::table::{hashbrown#1::table::Entry<'a, T, A>}::or_insert_with"
      [.move "_117" .other,.move "_124" .other]),
    (55,"_115",.other "&_116"),
    (55,"_114",.call "hashbrown#1::table::{hashbrown#1::table::OccupiedEntry<'a, T, A>}::get"
      [.move "_115" .other]),
    (56,"_113",.other "&(*_114)"),
    (56,"_112",.call "bald_resolve_names::{bald_resolve_names::ShardEntry}::global_index"
      [.move "_113" .other]),
    (57,"_130",.other "&(*_102)"),(57,"_131",.use (.copy "_112" .u32)),
    (57,"_129",.call "bald_resolve_occ::{bald_resolve_occ::Occ}::set_local"
      [.move "_130" .other,.move "_131" .u32])]

private def finish (t : Table) := writes t [
  (15,"_135",.use (.copy "_6" .u32)),(15,"_134",.cast .usize (.move "_135" .u32)),
  (15,"_137",.use (.copy "_30" .u32)),(15,"_136",.cast .usize (.move "_137" .u32)),
  (15,"_138",.binary (.add .panic) (.copy "_134" .usize) (.copy "_136" .usize)),
  (15,"_133",.use (.move "_138" .usize)),
  (15,"_140",.cast .usize (.read "bald_resolve_shard_state::LOCAL_MASK" .u32)),
  (15,"_141",.binary (.add .panic) (.copy "_140" .usize) (.int .usize 1)),
  (15,"_139",.use (.move "_141" .usize)),
  (15,"_132",.binary .le (.move "_133" .usize) (.move "_139" .usize)),
  (16,"_143",.use (.copy "_6" .u32)),(16,"_144",.use (.copy "_30" .u32)),
  (16,"_145",.use (.move "_26" .other)),
  (16,"_0",.construct ("()<u32, u32, hashbrown#1::table::HashTable<" ++
    "bald_resolve_names::ShardEntry, bald_input_storage::ArenaAlloc>>") none
    [.move "_143" .u32,.move "_144" .u32,.move "_145" .other])]

def checkFlow : IO Unit := do
  for (pc,test) in [(3,Test.variant "_10"),(14,.variant "_37"),(15,.value "move _132"),
      (23,.value "move _41"),(26,.variant "_42"),(32,.variant "_54"),(34,.variant "_63"),
      (40,.value "move _71"),(47,.variant "_99"),(50,.value "move _103")] do
    let some block := fn_worker[pc]?.join | throw (IO.userError s!"missing bb{pc}")
    let .switch actual .. := block.exit | throw (IO.userError s!"missing switch at bb{pc}")
    unless actual == test do throw (IO.userError s!"unexpected test at bb{pc}")
  check "start worker" fn_worker [[0,1]]
    [(0,"::into_iter",0),(2,"::next",1)] [] {stop := [2]}
  sequences "number shard ranges" fn_worker 1 (fun b => [(3,arm (b 0) "Some" "None")])
    (fun b => if b 0 then ["number","carry","next"] else ["allocate","ahead","files","first"])
    [(63,"::number_range","number"),(64,"move _16","carry"),(2,"::next","next"),
      (8,"::with_capacity_in","allocate"),(9,"::prefetch_ahead","ahead"),(10,"::len","files"),
      (13,"::next","first")] {entry := 3,stop := [2,13]} [3]
  sequences "file or return" fn_worker 2 (fun b => [(14,arm (b 0) "Some" "None"),(15,bit (b 1))])
    (fun b => if b 0 then ["file"] else ["limit",if b 1 then "return" else "panic"])
    [(23,"_40 =","file"),(15,"::LOCAL_MASK","limit"),(16,"_0 =","return"),(21,"::from_str","panic")]
    {entry := 14,stop := [21,23]} [14,15]
  sequences "prefetch" fn_worker 4
    (fun b => [(23,bit (b 0)),(26,arm (b 1) "Some" "*"),(32,arm (b 2) "Some" "*"),
      (34,arm (b 3) "Some" "*")])
    (fun b => (if b 0 then ["far"] ++ (if b 1 then ["offset"] else []) ++ ["near"] ++
      (if b 2 then ["first"] ++ (if b 3 then ["row"] else []) else []) else []) ++ ["mask"])
    [(25,"::get","far"),(27,"::prefetch_read","offset"),(31,"::get","near"),
      (33,"::get","first"),(35,"::prefetch_read","row"),(39,"::index","mask")]
    {entry := 23,stop := [39]} [23,26,32,34]
  sequences "mask" fn_worker 1 (fun b => [(40,bit (b 0))])
    (fun b => ["read","bit"] ++ if b 0 then ["skip"] else ["file","range","walk","next"])
    [(39,"::index","read"),(40,"panic.<<","bit"),(13,"::next","skip"),(42,"::index","file"),
      (43,"::index","range"),(44,"::into_iter","walk"),(46,"::next","next")]
    {entry := 39,stop := [13,46]} [40]
  sequences "occurrence" fn_worker 2
    (fun b => [(47,arm (b 0) "Some" "None"),(50,bit (b 1))])
    (fun b => if b 0 then ["keyed"] ++
      (if b 1 then [] else ["identity","entry","insert","get","local","store"]) ++ ["next"]
      else ["file"])
    [(49,"::keyed","keyed"),(52,"{closure#4}","identity"),(53,"::entry","entry"),
      (54,"::or_insert_with","insert"),(55,"::get","get"),(56,"::global_index","local"),
      (57,"::set_local","store"),(46,"::next","next"),(13,"::next","file")]
    {entry := 47,stop := [13,46]} [47,50]

def checkInputs : IO Unit := do
  rejectChanges data_fn_worker keyed [
    (0,"_6",.use (.int .u32 1)),(63,"_18",.use (.copy "_4" .usize)),
    (63,"_21",.use (.int .u32 0)),(64,"_6",.use (.move "_21" .u32))]
  rejectChanges data_fn_worker walk [
    (9,"_30",.use (.copy "_6" .u32)),(11,"_33",range (.int .usize 1) (.move "_34" .usize)),
    (39,"_76",.use (.copy "_4" .usize)),(40,"_78",.use (.copy "_40" .usize)),
    (40,"_72",.binary .or (.move "_73" .u16) (.move "_77" .u16)),
    (40,"_71",.binary .ne (.move "_72" .u16) (.int .u16 0)),
    (42,"_84",.use (.copy "_4" .usize)),(43,"_92",.use (.copy "_40" .usize)),
    (43,"_97",.binary (.add .panic) (.copy "_96" .usize) (.int .usize 2)),
    (43,"_94",.use (.copy "(*(*_80))[copy _92]" .u32)),
    (43,"_89",range (.move "_93" .usize) (.move "_90" .usize))]
  rejectChanges data_fn_worker intern [
    (49,"_104",.other "&(*_114)"),(52,"_110",.use (.copy "_4" .usize)),
    (53,"_119",.use (.int .u64 0)),(53,"_122",.other "&_6"),
    (54,"_125",.other "&_30"),(54,"_126",.other "&mut _6"),
    (57,"_130",.other "&(*_114)"),(57,"_131",.use (.copy "_30" .u32))]
  rejectChanges data_fn_worker finish [
    (15,"_137",.use (.copy "_6" .u32)),(15,"_141",.use (.move "_140" .usize)),
    (15,"_132",.binary .lt (.move "_133" .usize) (.move "_139" .usize)),
    (16,"_143",.use (.copy "_30" .u32))]

end ShardWorker

def main : IO Unit := do
  ShardWorker.checkFlow
  ShardWorker.checkInputs
  IO.println "Checked shard ranges, masked file walks, unkeyed publication and local bound."
