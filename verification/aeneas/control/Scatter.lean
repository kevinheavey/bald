import Decision
import Operands
import Control_bald_resolve_shards

/-! Check the ordinary occurrence walk around shard_offsets. The
sketch and plain counts use the same metadata as the scatter. The
keyed branch changes the file slot but both paths advance the cursor
and write the occurrence at its old position. -/
open Aeneas.Control Aeneas.Control.Data Observe Control_bald_resolve_shards
namespace Scatter

private def route (x : String) :=
  Rhs.call "bald_resolve_types::shard_of_hash" [.move x .u64]

private def bump (x : String) (n : Nat := 1) :=
  Rhs.binary (.add .panic) (.copy x .u32) (.int .u32 n)

private def sliceLength (x : String) := Rhs.call "core::slice::{[T]}::len" [.move x .other]

private def arena (op x n : String) :=
  Rhs.call ("bald_input_storage::{bald_input_storage::LinkArena<'arena, 'link>}::" ++ op)
    [.move x .other,.move n .usize]

private def symbols := Rhs.other "&(*(*_1._0).symbols) with_metadata(read (*_1._0).symbols.metadata)"
private def resultSlice := Rhs.other "&(*_20) with_metadata(read _20.metadata)"

private def iterate (x : String) :=
  Rhs.call ("core::slice::iter::{impl core::iter::traits::collect::IntoIterator<&'a T, " ++
    "core::slice::iter::Iter<'a, T>> for &'a [T]}::into_iter") [.move x .other]

private def advance (x : String) :=
  Rhs.call ("core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> " ++
    "for core::slice::iter::Iter<'a, T>}::next") [.move x .other]

private def counting (t : Table) := writes t [
  (0,"_5",.use (.copy "(*_1._0).first_global" .usize)),(0,"_7",symbols),(0,"_6",sliceLength "_7"),
  (1,"_4",.call "core::cmp::impls::{impl core::cmp::Ord for usize}::min"
    [.move "_5" .usize,.move "_6" .usize]),
  (2,"_10",symbols),(2,"_9",sliceLength "_10"),
  (3,"_11",.use (.copy "_4" .usize)),(3,"_12",.binary (.sub .panic) (.copy "_9" .usize) (.copy "_11" .usize)),
  (3,"_8",.use (.move "_12" .usize)),(3,"_14",.other "&(*_1._0)"),
  (3,"_13",.call "bald_input_types::{bald_input_types::ObjectFile<'link>}::gsym_meta_all" [.move "_14" .other]),
  (4,"_17",.use (.copy "_8" .usize)),(4,"_15",arena "slice_zeroed" "_16" "_17"),
  (5,"_19",.other "&(*_1._1)"),
  (5,"_18",.call "bald_resolve_types::{bald_resolve_types::WrapRenames<'link>}::is_empty" [.move "_19" .other]),
  (7,"_24",.other "[const 0u32; 16usize]"),
  (8,"_27",.use (.copy "_13" .other)),(16,"_42",.use (.copy "_13" .other)),
  (8,"_26",iterate "_27"),(9,"_28",.use (.move "_26" .other)),
  (10,"_31",.other "&mut _28"),(10,"_30",.other "&two-phase-mut (*_31)"),(10,"_29",advance "_30"),
  (16,"_41",iterate "_42"),(17,"_43",.use (.move "_41" .other)),
  (18,"_46",.other "&mut _43"),(18,"_45",.other "&two-phase-mut (*_46)"),(18,"_44",advance "_45"),
  (13,"_32",.use (.copy "(_29 as variant core::option::Option::Some)._0" .other)),
  (13,"_34",.use (.copy "(*_32).h" .u64)),(13,"_33",route "_34"),
  (14,"_35",.use (.copy "_33" .usize)),(14,"_36",bump "_24[copy _35]"),
  (14,"_24[copy _35]",.use (.move "_36" .u32)),
  (50,"_47",.use (.copy "(_44 as variant core::option::Option::Some)._0" .other)),
  (50,"_49",.use (.copy "(*_47).h" .u64)),(50,"_48",route "_49"),
  (51,"_50",bump "_24[copy _48]"),(51,"_24[copy _48]",.use (.move "_50" .u32)),
  (21,"_53",.other "&_24"),(21,"_52",.other "&(*_53)"),
  (21,"_51",.call "bald_resolve_shards::shard_offsets" [.move "_52" .other]),
  (22,"_54",.use (.copy "_51" .other)),(22,"_57",.use (.copy "_8" .usize)),
  (22,"_55",arena "slice_sparse_prefault" "_56" "_57"),
  (23,"_62",.other "&(*_13) with_metadata(read _13.metadata)"),
  (23,"_61",.call "core::slice::{[T]}::iter" [.move "_62" .other]),
  (24,"_60",.call "core::iter::traits::iterator::Iterator::enumerate" [.move "_61" .other]),
  (25,"_59",.call ("core::iter::traits::collect::{impl core::iter::traits::collect::IntoIterator" ++
    "<Clause0_Item, I> for I}::into_iter") [.move "_60" .other]),
  (26,"_63",.use (.move "_59" .other)),
  (27,"_66",.other "&mut _63"),(27,"_65",.other "&two-phase-mut (*_66)"),
  (27,"_64",.call ("core::iter::adapters::enumerate::{impl core::iter::traits::iterator::Iterator<" ++
    "(usize, Clause0_Item)> for core::iter::adapters::enumerate::Enumerate<I>}::next") [.move "_65" .other])]

private def publishing (t : Table) := writes t [
  (38,"_67",.use (.copy "(_64 as variant core::option::Option::Some)._0.0" .usize)),
  (38,"_68",.use (.copy "(_64 as variant core::option::Option::Some)._0.1" .other)),
  (38,"_72",.use (.copy "(*_68).h" .u64)),(38,"_71",route "_72"),
  (39,"_70",.use (.copy "_54[copy _71]" .u32)),(39,"_69",.cast .usize (.move "_70" .u32)),
  (39,"_74",.use (.copy "(*_68).h" .u64)),(39,"_73",route "_74"),
  (40,"_75",bump "_54[copy _73]"),(40,"_54[copy _73]",.use (.move "_75" .u32)),
  (40,"_77",.other "&(*_1._3)"),(40,"_79",.use (.copy "(*_1._4)" .other)),
  (40,"_80",.use (.copy "_67" .usize)),(40,"_82",.use (.copy "(*_68).h" .u64)),
  (40,"_83",.use (.copy "(*_68).c" .u64)),(40,"_85",.use (.copy "(*_68).len" .u32)),
  (40,"_84",.cast .usize (.move "_85" .u32)),
  (40,"_81",.construct "()<u64, u64, usize>" none [.move "_82" .u64,.move "_83" .u64,.move "_84" .usize]),
  (23,"_58",.use (.int .u16 0)),
  (41,"_89",.use (.copy "_76" .u32)),(41,"_88",.binary .eq (.move "_89" .u32) (.int .u32 0)),
  (41,"_87",.call "core::convert::num::{impl core::convert::From<bool> for u16}::from" [.move "_88" .bool]),
  (42,"_91",.use (.copy "(*_68).h" .u64)),(42,"_90",route "_91"),
  (43,"_86",.binary (.shl .panic) (.move "_87" .u16) (.move "_90" .usize)),
  (43,"_58",.binary .or (.copy "_58" .u16) (.move "_86" .u16)),
  (43,"_93",.use (.copy "_76" .u32)),(43,"_92",.binary .ne (.move "_93" .u32) (.int .u32 0)),
  (44,"_95",.use (.copy "_76" .u32)),(44,"_94",.call "bald_resolve_shards::encode_key" [.move "_95" .u32]),
  (45,"_96",.use (.copy "_67" .usize)),(45,"(*_15)[copy _96]",.use (.move "_94" .u32)),
  (47,"_99",.use (.copy "_69" .usize)),(47,"_98",.other "&two-phase-mut (*_55)[copy _99]"),
  (47,"_103",.use (.copy "_4" .usize)),(47,"_104",.use (.copy "_67" .usize)),
  (47,"_105",.binary (.add .panic) (.copy "_103" .usize) (.copy "_104" .usize)),
  (47,"_102",.use (.move "_105" .usize)),(47,"_101",.cast .u32 (.move "_102" .usize)),
  (47,"_106",.use (.copy "(*_68).len" .u32)),(47,"_107",.use (.copy "(*_68).c" .u64)),
  (47,"_109",.use (.copy "_76" .u32)),(47,"_108",.binary .ne (.move "_109" .u32) (.int .u32 0)),
  (47,"_100",.call "bald_resolve_occ::{bald_resolve_occ::Occ}::original"
    [.move "_101" .u32,.move "_106" .u32,.move "_107" .u64,.move "_108" .bool]),
  (48,"_97",.call "core::mem::maybe_uninit::{core::mem::maybe_uninit::MaybeUninit<T>}::write"
    [.move "_98" .other,.move "_100" .other]),
  (29,"_110",.use (.move "_55" .other)),(29,"_111",.use (.copy "_51" .other)),
  (29,"_112",.use (.copy "_58" .u16)),(29,"_20",.use (.move "_23.0" .other)),
  (29,"_21",.use (.copy "_23.1" .other)),(29,"_22",.use (.copy "_23.2" .u16)),
  (29,"_114",resultSlice),(29,"_116",resultSlice),(29,"_115",sliceLength "_116"),
  (30,"_113",.call "bald_parallel_write::assume_init_prefix" [.move "_114" .other,.move "_115" .usize])]

-- Region numbers in tuple type names depend on unrelated compiler
-- choices. Check tuple construction and every argument in order.
private def tuple (t : Table) (pc : Nat) (lhs : String) (want : List Arg) :=
  match at? t pc lhs with
  | some (.construct ty none args) => ty.startsWith "()<" && args == want
  | _ => false

private def assembled (t : Table) :=
  (match at? t 40 "_76" with
   | some (.call name args) => name.contains " for bald_resolve_shards::resolve_phase1::{closure#13}<" &&
       name.endsWith "::call" && args == [.move "_77" .other,.move "_78" .other]
   | _ => false) &&
  tuple t 40 "_78" [.move "_79" .other,.move "_80" .usize,.move "_81" .other] &&
  tuple t 29 "_23" [.move "_110" .other,.move "_111" .other,.move "_112" .u16] &&
  tuple t 32 "_117" [.move "_118" .other,.move "_119" .other] &&
  tuple t 33 "_123" [.move "_124" .other,.move "_125" .u16,.move "_126" .other] &&
  tuple t 34 "_0" [.move "_117" .other,.move "_123" .other] &&
  writes t [(31,"_118",.use (.copy "_113" .other)),(31,"_122",.use (.copy "_21" .other)),
    (31,"_120",.call "bald_input_storage::{bald_input_storage::LinkArena<'arena, 'link>}::boxed"
      [.move "_121" .other,.move "_122" .other]),(32,"_119",.other "&(*_120)"),
    (32,"_124",.call "alloc::vec::{alloc::vec::Vec<T>}::new" []),
    (33,"_125",.use (.copy "_22" .u16)),(33,"_126",.use (.move "_15" .other))]

def checkFlow : IO Unit := do
  for (pc,test) in [(6,Test.value "move _18"),(7,.variant "(*_1._2)"),(11,.variant "_29"),
      (19,.variant "_44"),(28,.variant "_64"),(43,.value "move _92")] do
    let some block := fn_scatter[pc]?.join | throw (IO.userError s!"missing bb{pc}")
    let .switch actual .. := block.exit | throw (IO.userError s!"missing switch at bb{pc}")
    unless actual == test do throw (IO.userError s!"unexpected test at bb{pc}")
  sequences "choose count" fn_scatter 2
    (fun b => [(6,bit (b 0)),(7,arm (b 1) "Some" "*")])
    (fun b => ["length","metadata","slots","wrap"] ++
      if b 0 then ["zero",if b 1 then "sketch" else "plain"] else ["wrapped"])
    [(3,"panic.-","length"),(3,"::gsym_meta_all","metadata"),(4,"::slice_zeroed","slots"),
      (5,"::is_empty","wrap"),(7,"[const 0u32","zero"),(8,"::into_iter","sketch"),
      (16,"::into_iter","plain"),(52,"::new","wrapped")] {stop := [10,18,52]} [6,7]
  for (entry,row,count,back) in [(11,13,14,10),(19,50,51,18)] do
    sequences "count" fn_scatter 1 (fun b => [(entry,arm (b 0) "Some" "None")])
      (fun b => if b 0 then ["route","increment","next"] else ["offsets"])
      [(row,"::shard_of_hash","route"),(count,"panic.+","increment"),(back,"::next","next"),
        (21,"::shard_offsets","offsets")] {entry,stop := [back,21]} [entry]
  check "start scatter" fn_scatter [[0,1,2,3,4]]
    [(21,"::shard_offsets",0),(22,"::slice_sparse_prefault",1),(23,"::iter",2),
      (24,"::enumerate",3),(27,"::next",4)] [] {entry := 21,stop := [27]}
  sequences "scatter" fn_scatter 2
    (fun b => [(28,arm (b 0) "Some" "None"),(43,bit (b 1))])
    (fun b => if b 0 then ["route","position","advance","key","mask"] ++
      (if b 1 then ["encode","slot"] else []) ++ ["row","write","next"] else ["length","ready"])
    [(38,"::shard_of_hash","route"),(39,"_54[copy _71]","position"),(40,"panic.+","advance"),
      (40,"{closure#13}","key"),(43,"panic.<<","mask"),(44,"::encode_key","encode"),
      (45,"(*_15)[copy _96]","slot"),(47,"::original","row"),(48,"::write","write"),
      (27,"::next","next"),(29,"::len","length"),(30,"::assume_init_prefix","ready")]
    {entry := 28,stop := [27,30]} [28,43]

  check "return initialized occurrences" fn_scatter [[0,1,2,3,4]]
    [(30,"::assume_init_prefix",0),(31,"::boxed",1),(32,"::new",2),
      (33,"move _15",3),(34,"move _117",4)] [] {entry := 30}

def checkInputs : IO Unit := do
  rejectChanges data_fn_scatter counting [
    (3,"_11",.use (.copy "_9" .usize)),(7,"_24",.other "[const 1u32; 16usize]"),
    (8,"_27",.use (.copy "_15" .other)),(14,"_36",bump "_24[copy _35]" 2),
    (50,"_49",.use (.copy "(*_47).c" .u64)),(51,"_50",bump "_24[copy _48]" 0),
    (21,"_53",.other "&_15"),(22,"_54",.use (.copy "_24" .other)),
    (22,"_57",.use (.copy "_4" .usize)),(23,"_62",.other "&(*_15)")]
  rejectChanges data_fn_scatter assembled [
    (40,"_78",.construct "()<>" none [.move "_79" .other,.move "_69" .usize,.move "_81" .other]),
    (29,"_23",.construct "()<>" none [.move "_110" .other,.move "_54" .other,.move "_112" .u16]),
    (31,"_122",.use (.copy "_54" .other)),(33,"_125",.use (.int .u16 0)),
    (34,"_0",.construct "()<>" none [.move "_123" .other,.move "_117" .other])]
  rejectChanges data_fn_scatter publishing [
    (39,"_70",.use (.copy "_51[copy _71]" .u32)),(39,"_74",.use (.copy "(*_68).c" .u64)),
    (40,"_75",bump "_54[copy _73]" 2),(40,"_80",.use (.copy "_69" .usize)),
    (41,"_88",.binary .ne (.move "_89" .u32) (.int .u32 0)),
    (43,"_58",.use (.move "_86" .u16)),(45,"_96",.use (.copy "_69" .usize)),
    (47,"_99",.use (.copy "_67" .usize)),(47,"_103",.use (.copy "_8" .usize)),
    (47,"_107",.use (.copy "(*_68).h" .u64)),(47,"_108",.use (.move "_88" .bool)),
    (29,"_111",.use (.copy "_54" .other)),(30,"_113",.call "bald_parallel_write::assume_init_prefix"
      [.move "_114" .other,.move "_4" .usize])]

end Scatter

def main : IO Unit := do
  Scatter.checkFlow
  Scatter.checkInputs
  IO.println "Checked ordinary occurrence counts, shard cursor writes and initialized extent."
