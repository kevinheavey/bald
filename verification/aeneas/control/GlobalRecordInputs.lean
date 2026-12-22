import Control_bald_layout_assign_symbols
import Operands

/-! Operands of collect_global_records. Keep the width, bounds of
both slices, callback argument positions, captured inputs and two
uses of base + index tied to the compiled collector. -/
open Aeneas.Control.Data Observe Control_bald_layout_assign_symbols
namespace GlobalRecords

private def root := "bald_layout_assign_symbols::collect_global_records::"

private def captures (t : Table) (pc : Nat) (v head : String) (args : List Arg) :=
  match at? t pc v with
  | some (.construct name none fields) => name.startsWith head && fields == args
  | _ => false

private def calls (t : Table) (pc : Nat) (v head : String) (args : List Arg) :=
  match at? t pc v with
  | some (.call name inputs) => name.startsWith head && name.endsWith "::call" && inputs == args
  | _ => false

private def length (v : String) := Rhs.call "core::slice::{[T]}::len" [.move v .other]

private def chunks (par xs width : String) :=
  Rhs.call "bald_par::{bald_par::Par}::chunks_mut" [.move par .other,.move xs .other,.move width .usize]

private def rangeTo (v : String) :=
  Rhs.construct "core::ops::range::RangeTo<usize>" none [.move v .usize]

private def returned (variant : Nat) (value : String) :=
  Rhs.construct "core::result::Result<alloc::vec::Vec<core::option::Option<T>>, anyhow::Error>"
    (some variant) [.move value .other]

def collector (t : Table) := writes t [
    (0,"_7",.use (.move "_2.0" .other)),(0,"_8",.use (.move "_2.1" .other)),
    (0,"_10",.use (.copy "_4" .usize)),
    (0,"_9",.call "core::cmp::impls::{impl core::cmp::Ord for usize}::max"
      [.move "_10" .usize,.read "bald_layout_assign_symbols::MINIMUM_RECORD_RUN" .usize]),
    (1,"_12",.construct "core::option::Option<anyhow::Error>" (some 0) []),
    (1,"_11",.call "bald_par::{bald_par::Mutex<T>}::new" [.move "_12" .other]),
    (2,"_15",.other "&two-phase-mut (*_8) with_metadata(read _8.metadata)"),
    (2,"_18",.other "&(*_7) with_metadata(read _7.metadata)"),(2,"_17",length "_18"),
    (3,"_16",rangeTo "_17"),
    (3,"_14",.call "core::slice::{[T]}::get_mut" [.move "_15" .other,.move "_16" .other]),
    (4,"_13",.call "core::option::{core::option::Option<T>}::expect" [.move "_14" .other,.move "_19" .other]),
    (5,"_22",.other "&(*_7) with_metadata(read _7.metadata)"),(5,"_21",length "_22"),
    (6,"_23",.call "bald_parallel_write::prefetch_ahead" []),
    (7,"_25",.other "&(*_3) with_metadata(read _3.metadata)"),
    (7,"_27",.other "&_24"),(7,"_28",.other "&_6"),(7,"_31",.other "&(*_1)"),
    (7,"_32",.other "&two-phase-mut (*_7) with_metadata(read _7.metadata)"),
    (7,"_33",.use (.copy "_9" .usize)),(7,"_30",chunks "_31" "_32" "_33"),
    (8,"_35",.other "&(*_1)"),(8,"_36",.other "&two-phase-mut (*_13) with_metadata(read _13.metadata)"),
    (8,"_37",.use (.copy "_9" .usize)),(8,"_34",chunks "_35" "_36" "_37"),
    (9,"_29",.call "rayon::iter::IndexedParallelIterator::zip" [.move "_30" .other,.move "_34" .other]),
    (10,"_40",.use (.move "_29" .other)),
    (10,"_39",.call "rayon::iter::IndexedParallelIterator::enumerate" [.move "_40" .other]),
    (11,"_42",.other "&_9"),(11,"_43",.other "&_23"),(11,"_44",.other "&_26"),
    (11,"_45",.other "&_24"),(11,"_46",.other "&_5"),(11,"_47",.other "&_11"),
    (11,"_38",.call "rayon::iter::ParallelIterator::map" [.move "_39" .other,.move "_41" .other]),
    (12,"_49",.use (.move "_38" .other)),(12,"_51",.other "&_9"),(12,"_52",.other "&_21"),
    (12,"_48",.call "bald_parallel_write::runs::collect" [.move "_49" .other,.move "_50" .other]),
    (13,"_54",.use (.move "_11" .other)),
    (13,"_53",.call "bald_par::{bald_par::Mutex<T>}::into_inner" [.move "_54" .other]),
    (15,"_55",.use (.move "(_53 as variant core::option::Option::Some)._0" .other)),
    (15,"_56",.use (.move "_55" .other)),(15,"_0",returned 1 "_56"),
    (25,"_57",.use (.move "_48" .other)),(25,"_0",returned 0 "_57")] &&
  captures t 7 "_24" (root ++ "{closure}<") [.move "_25" .other] &&
  captures t 7 "_26" (root ++ "{closure#1}<") [.move "_27" .other,.move "_28" .other] &&
  captures t 11 "_41" (root ++ "{closure#2}<") [.move "_42" .other,.move "_43" .other,
    .move "_44" .other,.move "_45" .other,.move "_46" .other,.move "_47" .other] &&
  captures t 12 "_50" (root ++ "{closure#3}<") [.move "_51" .other,.move "_52" .other]

def boundary (t : Table) := writes t [
  (0,"_3",.use (.move "_2.0" .usize)),(0,"_5",.use (.copy "_3" .usize)),
  (0,"_6",.use (.copy "(*(*_1)._0)" .usize)),
  (0,"_4",.call "core::num::{usize}::saturating_mul" [.move "_5" .usize,.move "_6" .usize]),
  (1,"_7",.use (.copy "(*(*_1)._1)" .usize)),
  (1,"_0",.call "core::cmp::impls::{impl core::cmp::Ord for usize}::min"
    [.move "_4" .usize,.move "_7" .usize])]

def chunk (t : Table) := writes t [
    (0,"_3",.use (.move "_2.0" .other)),(0,"_4",.use (.copy "_3.0" .usize)),
    (0,"_5",.use (.move "_3.1.0" .other)),(0,"_6",.use (.move "_3.1.1" .other)),
    (0,"_8",.use (.copy "_4" .usize)),(0,"_9",.use (.copy "(*(*_1)._0)" .usize)),
    (0,"_10",.binary (.mul .panic) (.copy "_8" .usize) (.copy "_9" .usize)),
    (0,"_7",.use (.move "_10" .usize)),(0,"_11",.use (.copy "(*(*_1)._1)" .bool)),
    (29,"_74",.other "&mut (*_6) with_metadata(read _6.metadata)"),
    (29,"_77",.other "&(*_5) with_metadata(read _5.metadata)"),(29,"_76",length "_77"),
    (30,"_75",rangeTo "_76"),(30,"_73",.call
      "core::slice::index::{impl core::ops::index::IndexMut<I, Clause0_Output> for [T]}::index_mut"
      [.move "_74" .other,.move "_75" .other]),
    (31,"_72",.other "&mut (*_73) with_metadata(read _73.metadata)"),
    (31,"_83",.other "&(*(*_1)._2)"),(31,"_84",.other "&(*(*_1)._3)"),
    (31,"_85",.other "&(*(*_1)._4)"),(31,"_86",.other "&(*(*_1)._5)"),
    (31,"_78",.use (.copy "_82.0" .other)),(31,"_79",.use (.copy "_82.1" .other)),
    (31,"_80",.use (.copy "_82.2" .other)),(31,"_81",.use (.copy "_82.3" .other)),
    (31,"_89",.other "&(*_5) with_metadata(read _5.metadata)"),(31,"_88",length "_89"),
    (32,"_87",.construct "core::ops::range::Range<usize>" none [.int .usize 0,.move "_88" .usize]),
    (32,"_0",.call "core::iter::traits::iterator::Iterator::map" [.move "_87" .other,.move "_90" .other])] &&
  captures t 31 "_82" "()<" [.move "_83" .other,.move "_84" .other,.move "_85" .other,.move "_86" .other] &&
  captures t 32 "_90" (root ++ "{closure#2}::{closure}<")
    [.copy "(*(*_1)._1)" .bool,.move "_5" .other,.copy "_78" .other,.copy "_7" .usize,
     .copy "_79" .other,.copy "_80" .other,.move "_72" .other,.copy "_81" .other]

def index (t : Table) := writes t [
    (0,"_3",.use (.move "_2.0" .usize)),(0,"_4",.use (.copy "(*_1)._0" .bool)),
    (16,"_57",.other "&(*(*_1)._4)"),(16,"_60",.use (.copy "(*_1)._3" .usize)),
    (16,"_61",.use (.copy "_3" .usize)),
    (16,"_62",.binary (.add .panic) (.copy "_60" .usize) (.copy "_61" .usize)),
    (16,"_59",.use (.move "_62" .usize)),(16,"_58",.construct "()<usize>" none [.move "_59" .usize]),
    (18,"_0",.construct "core::option::Option<T>" (some 0) []),
    (19,"_64",.other "&(*(*_1)._5)"),(19,"_67",.use (.copy "(*_1)._3" .usize)),
    (19,"_68",.use (.copy "_3" .usize)),
    (19,"_69",.binary (.add .panic) (.copy "_67" .usize) (.copy "_68" .usize)),
    (19,"_66",.use (.move "_69" .usize)),(19,"_73",.use (.copy "_3" .usize)),
    (19,"_72",.other "&mut (*(*_1)._1)[copy _73]"),(19,"_71",.other "&mut (*_72)"),
    (19,"_76",.use (.copy "_3" .usize)),(19,"_75",.other "&mut (*(*_1)._6)[copy _76]"),
    (19,"_74",.other "&mut (*_75)"),
    (21,"_77",.use (.move "(_63 as variant core::result::Result::Ok)._0" .other)),
    (21,"_0",.use (.move "_77" .other)),
    (23,"_78",.use (.move "(_63 as variant core::result::Result::Err)._0" .other)),
    (23,"_80",.other "&(*(*_1)._7)"),
    (23,"_79",.call "bald_par::{bald_par::Mutex<T>}::with" [.move "_80" .other,.move "_81" .other]),
    (24,"_0",.construct "core::option::Option<T>" (some 0) [])] &&
  calls t 16 "_56" (root ++ "{impl core::ops::function::Fn<(usize,)> for " ++ root ++ "{closure}<")
    [.move "_57" .other,.move "_58" .other] &&
  captures t 19 "_70" "()<" [.move "_71" .other,.move "_74" .other] &&
  captures t 19 "_65" "()<usize," [.move "_66" .usize,.move "_70" .other] &&
  calls t 19 "_63" "TraitClause1<" [.move "_64" .other,.move "_65" .other] &&
  captures t 23 "_81" (root ++ "{closure#2}::{closure}::{closure}<") [.move "_78" .other]

def saveError (t : Table) := writes t [
  (0,"_3",.use (.move "_2.0" .other)),(0,"_5",.use (.move "_1._0" .other)),
  (0,"_4",.construct "core::option::Option<anyhow::Error>" (some 1) [.move "_5" .other]),
  (2,"(*_3)",.use (.move "_4" .other))]

def bitmap (t : Table) := writes t [
    (0,"_3",.use (.move "_2.0" .usize)),
    (0,"_5",.other "&(*(*_1)._0) with_metadata(read (*_1)._0.metadata)"),
    (0,"_7",.use (.copy "_3" .usize)),
    (0,"_4",.call "core::slice::{[T]}::get" [.move "_5" .other,.move "_6" .usize]),
    (1,"_9",.other "&_3"),
    (1,"_0",.call "core::option::{core::option::Option<T>}::is_some_and"
      [.move "_4" .other,.move "_8" .other])] &&
  captures t 1 "_8" (root ++ "{closure}::{closure}<") [.move "_9" .other]

def testBit (t : Table) := writes t [
  (0,"_3",.use (.move "_2.0" .other)),(0,"_5",.use (.copy "_3" .other)),
  (0,"_8",.use (.copy "(*_1._0)" .usize)),
  (0,"_6",.binary (.shl .panic) (.int .u64 1) (.move "_7" .usize)),
  (0,"_4",.call "core::ops::bit::{impl core::ops::bit::BitAnd<u64, u64> for &'_0 u64}::bitand"
    [.move "_5" .other,.move "_6" .u64]),
  (1,"_0",.binary .ne (.move "_4" .u64) (.int .u64 0))]

def sizes (minimum swept bit : Table) : Option (Nat × Nat) := do
  let some (.use (.int .usize (.ofNat n))) := at? minimum 0 "_0" | none
  let some (.binary (.div .panic) (.move "_7" .usize) (.int .usize (.ofNat w))) :=
    at? swept 0 "_6" | none
  let some (.binary (.rem .panic) (.move "_8" .usize) (.int .usize (.ofNat k))) :=
    at? bit 0 "_7" | none
  guard (w = k)
  return (n,w)

def project : Option (Nat × Nat) := do
  guard (collector data_fn_collect && chunk data_fn_chunk && index data_fn_index &&
    boundary data_fn_boundary && saveError data_fn_error && bitmap data_fn_swept && testBit data_fn_bit)
  sizes data_fn_minimum data_fn_swept data_fn_bit

set_option maxRecDepth 32768
set_option maxHeartbeats 36000000

theorem paired : collector data_fn_collect := by decide +kernel
theorem clamped : boundary data_fn_boundary := by decide +kernel
theorem chunked : chunk data_fn_chunk := by decide +kernel
theorem indexed : index data_fn_index := by decide +kernel
theorem saved : saveError data_fn_error := by decide +kernel
theorem swept : bitmap data_fn_swept := by decide +kernel
theorem tested : testBit data_fn_bit := by decide +kernel
theorem widths : sizes data_fn_minimum data_fn_swept data_fn_bit = some (1024,64) := by decide +kernel

theorem projected : project = some (1024,64) := by
  simp [project,paired,chunked,indexed,clamped,saved,swept,tested,widths]
  rfl

#print axioms projected

end GlobalRecords
