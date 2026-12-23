import Decision
import Operands
import Control_bald_resolve_walk

/-! Check name_of at the first write of a global. Original names
come either from a zero-length constant or the exact range starting
at st_name. Keep the wrapped side-table path separate. -/
open Aeneas.Control Aeneas.Control.Data Observe Control_bald_resolve_walk
namespace ShardSpelling

private def original := "(_5 as variant bald_resolve_occ::OccName::Original)."

private def result (t : Table) := writes t [(12,"_0",.other "&(*_4) with_metadata(read _4.metadata)")]

private def empty (t : Table) : Bool := Id.run do
  let some (.other cast) := at? t 3 "_4" | return false
  return cast.startsWith "unsize_cast<&'" && cast.endsWith " [u8], 0usize>(move _29)" && result t && writes t [
    (0,"_6",.other "&(*_3)"),(0,"_5",.call "bald_resolve_occ::{bald_resolve_occ::Occ}::name" [.move "_6" .other]),
    (3,"_48",.array []),(3,"_30",.other "&_48"),(3,"_29",.other "&(*_30)")]

private def range (start stop : String) :=
  Rhs.construct "core::ops::range::Range<usize>" none [.move start .usize,.move stop .usize]

private def sliceIndex :=
  "core::slice::index::{impl core::ops::index::Index<I, Clause0_Output> for [T]}::index"

private def borrow (t : Table) := result t && writes t [
  (4,"_31",.use (.copy (original ++ "len") .usize)),(4,"_34",.use (.copy "_2" .usize)),
  (4,"_33",.use (.copy "(*_1.files)[copy _34]" .other)),
  (4,"_38",.use (.copy "(*_3).0" .u32)),(4,"_37",.cast .usize (.move "_38" .u32)),
  (4,"_36",.use (.copy "(*(*_33).symbols)[copy _37].st_name" .u32)),(4,"_35",.cast .usize (.move "_36" .u32)),
  (4,"_41",.other "&(*(*_33).strtab) with_metadata(read (*_33).strtab.metadata)"),
  (4,"_43",.use (.copy "_35" .usize)),(4,"_45",.use (.copy "_35" .usize)),(4,"_46",.use (.copy "_31" .usize)),
  (4,"_47",.binary (.add .panic) (.copy "_45" .usize) (.copy "_46" .usize)),
  (4,"_44",.use (.move "_47" .usize)),(4,"_42",range "_43" "_44"),
  (4,"_40",.call sliceIndex [.move "_41" .other,.move "_42" .other]),
  (5,"_39",.other "&(*_40) with_metadata(read _40.metadata)"),
  (5,"_32",.other "&(*_39) with_metadata(read _39.metadata)"),
  (5,"_4",.other "&(*_32) with_metadata(read _32.metadata)")]

private def index (vec slot : String) :=
  Rhs.call "alloc::vec::{impl core::ops::index::Index<I, Clause0_Output> for alloc::vec::Vec<T>}::index"
    [.move vec .other,.move slot .usize]

private def wrapped (t : Table) : Bool := Id.run do
  let some (.construct _ none args) := at? t 8 "_14" | return false
  return args == [.move "_15" .other,.move "_16" .other] && result t && writes t [
    (6,"_7",.use (.copy "(_5 as variant bald_resolve_occ::OccName::Wrapped).index" .usize)),
    (6,"_11",.use (.copy "_2" .usize)),(6,"_10",.other "&(*_1.wrapped)[copy _11]"),
    (6,"_12",.use (.copy "_7" .usize)),(6,"_9",index "_10" "_12"),(7,"_8",.other "&(*_9)"),
    (8,"_15",.other "&(*_8).sym"),(8,"_16",.other "&(*_3).0"),
    (8,"_17",.use (.copy "_14.0" .other)),(8,"_18",.use (.copy "_14.1" .other)),
    (8,"_20",.use (.copy "(*_17)" .u32)),(8,"_21",.use (.copy "(*_18)" .u32)),
    (8,"_19",.binary .eq (.move "_20" .u32) (.move "_21" .u32)),
    (11,"_4",.other "&(*(*_8).name) with_metadata(read (*_8).name.metadata)")]

def checkFlow : IO Unit := do
  for (pc,test) in [(1,Test.variant "_5"),(2,.value ("copy " ++ original ++ "len")),
      (7,.value "move _13"),(8,.value "move _19")] do
    let some (some block) := fn_spelling[pc]? | throw (IO.userError s!"missing bb{pc}")
    let .switch actual .. := block.exit | throw (IO.userError s!"missing switch at bb{pc}")
    unless actual == test do throw (IO.userError s!"unexpected test at bb{pc}")
  sequences "borrow name" fn_spelling 4 (fun b => [(1,arm (b 0) "Original" "Wrapped"),
      (2,arm (b 1) "0usize" "*"),(7,bit (b 2)),(8,bit (b 3))])
    (fun b => ["name"] ++ if b 0 then
        (if b 1 then ["empty"] else ["range","slice"])
      else ["wrapped"] ++ (if b 2 then ["compare"] else []) ++
        if b 2 && !b 3 then ["panic"] else ["side"])
    [(0,"::name","name"),(3,"_48 =","empty"),(4,"::index","range"),(5,"_4 =","slice"),
      (6,"::index","wrapped"),(8,"_19 =","compare"),(10,"_22 =","panic"),(11,"_4 =","side")]
    {stop := [10,12]} [1,2,7,8]

def checkInputs : IO Unit := do
  rejectChanges data_fn_spelling empty [
    (0,"_6",.other "&(*_1)"),(3,"_48",.array [.int .u8 0]),
    (3,"_4",.other "unsize_cast<&'105 [u8], 1usize>(move _29)"),(12,"_0",.other "&(*_3)")]
  rejectChanges data_fn_spelling borrow [
    (4,"_31",.use (.copy "_2" .usize)),(4,"_34",.use (.copy "_37" .usize)),(4,"_38",.use (.copy "(*_3).1" .u32)),
    (4,"_36",.use (.copy "(*(*_33).symbols)[copy _2].st_name" .u32)),
    (4,"_36",.use (.copy "(*(*_33).symbols)[copy _37].st_size" .u32)),
    (4,"_41",.other "&(*(*_33).strtab) with_metadata(read (*_33).symbols.metadata)"),
    (4,"_43",.use (.copy "_37" .usize)),(4,"_45",.use (.copy "_37" .usize)),(4,"_46",.use (.copy "_37" .usize)),
    (4,"_47",.binary (.add .panic) (.copy "_45" .usize) (.copy "_45" .usize)),
    (4,"_42",range "_44" "_43"),(4,"_42",range "_43" "_46"),
    (4,"_40",.call "core::slice::{[T]}::get_unchecked" [.move "_41" .other,.move "_42" .other]),
    (5,"_39",.other "&(*_41) with_metadata(read _41.metadata)"),
    (5,"_32",.other "&(*_39) with_metadata(read _41.metadata)")]
  rejectChanges data_fn_spelling wrapped [
    (6,"_11",.use (.copy "_7" .usize)),(6,"_9",index "_10" "_11"),(8,"_16",.other "&(*_8).sym"),
    (8,"_19",.binary .ne (.move "_20" .u32) (.move "_21" .u32)),(11,"_4",.other "&(*_8)")]

end ShardSpelling

def main : IO Unit := do
  ShardSpelling.checkFlow
  ShardSpelling.checkInputs
  IO.println "Checked empty names, ELF string ranges and wrapped name lookups."
