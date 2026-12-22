import Decision
import Operands
import Control_bald_resolve_shards

/-! Check name_of at the first write of a global. Original names
come either from a zero-length constant or the exact range starting
at st_name. Keep the wrapped side-table path separate. -/
open Aeneas.Control Aeneas.Control.Data Observe Control_bald_resolve_shards
namespace ShardSpelling

private def original := "(_6 as variant bald_resolve_occ::OccName::Original)."

-- The lifetime of the returned slice depends on the borrow site.
private def pair (t : Table) (pc : Nat) (ptr word : String) : Bool :=
  match at? t pc "_0" with
  | some (.construct _ none args) => args == [.move ptr .other,.move word .u64]
  | _ => false

private def empty (t : Table) : Bool := Id.run do
  let some (.other cast) := at? t 3 "_35" | return false
  return cast.startsWith "unsize_cast<&'" && cast.endsWith " [u8], 0usize>(move _36)" &&
    pair t 3 "_35" "_38" && writes t [
    (0,"_3",.use (.move "_2.0" .usize)),(0,"_4",.use (.move "_2.1" .other)),
    (0,"_5",.use (.move "_2.2" .other)),(0,"_7",.other "&(*_5)"),
    (0,"_6",.call "bald_resolve_occ::{bald_resolve_occ::Occ}::name" [.move "_7" .other]),
    (3,"_34",.use (.copy (original ++ "confirm") .u64)),(3,"_57",.array []),
    (3,"_37",.other "&_57"),(3,"_36",.other "&(*_37)"),(3,"_38",.use (.copy "_34" .u64))]

private def range (start stop : String) :=
  Rhs.construct "core::ops::range::Range<usize>" none [.move start .usize,.move stop .usize]

private def sliceIndex :=
  "core::slice::index::{impl core::ops::index::Index<I, Clause0_Output> for [T]}::index"

private def borrow (t : Table) := pair t 5 "_55" "_56" && writes t [
  (4,"_39",.use (.copy (original ++ "len") .usize)),
  (4,"_40",.use (.copy (original ++ "confirm") .u64)),
  (4,"_43",.use (.copy "(*_5).0" .u32)),(4,"_42",.cast .usize (.move "_43" .u32)),
  (4,"_41",.other "&(*(*(*_4)).symbols)[copy _42]"),
  (4,"_45",.use (.copy "(*_41).st_name" .u32)),(4,"_44",.cast .usize (.move "_45" .u32)),
  (4,"_48",.other "&(*(*(*_4)).strtab) with_metadata(read (*(*_4)).strtab.metadata)"),
  (4,"_50",.use (.copy "_44" .usize)),(4,"_52",.use (.copy "_44" .usize)),
  (4,"_53",.use (.copy "_39" .usize)),
  (4,"_54",.binary (.add .panic) (.copy "_52" .usize) (.copy "_53" .usize)),
  (4,"_51",.use (.move "_54" .usize)),(4,"_49",range "_50" "_51"),
  (4,"_47",.call sliceIndex [.move "_48" .other,.move "_49" .other]),
  (5,"_46",.other "&(*_47) with_metadata(read _47.metadata)"),
  (5,"_55",.other "&(*_46) with_metadata(read _46.metadata)"),(5,"_56",.use (.copy "_40" .u64))]

private def index (vec slot : String) :=
  Rhs.call "alloc::vec::{impl core::ops::index::Index<I, Clause0_Output> for alloc::vec::Vec<T>}::index"
    [.move vec .other,.move slot .usize]

private def wrapped (t : Table) : Bool := Id.run do
  let some (.construct _ none args) := at? t 9 "_17" | return false
  return args == [.move "_18" .other,.move "_19" .other] && pair t 12 "_32" "_33" && writes t [
    (6,"_8",.use (.copy "(_6 as variant bald_resolve_occ::OccName::Wrapped).index" .usize)),
    (6,"_13",.other "&(*(*_1)._0)"),(6,"_14",.use (.copy "_3" .usize)),(6,"_12",index "_13" "_14"),
    (7,"_11",.other "&(*_12)"),(7,"_15",.use (.copy "_8" .usize)),(7,"_10",index "_11" "_15"),
    (8,"_9",.other "&(*_10)"),(9,"_18",.other "&(*_9).sym"),(9,"_19",.other "&(*_5).0"),
    (9,"_20",.use (.copy "_17.0" .other)),(9,"_21",.use (.copy "_17.1" .other)),
    (9,"_23",.use (.copy "(*_20)" .u32)),(9,"_24",.use (.copy "(*_21)" .u32)),
    (9,"_22",.binary .eq (.move "_23" .u32) (.move "_24" .u32)),
    (12,"_32",.other "&(*(*_9).name) with_metadata(read (*_9).name.metadata)"),
    (12,"_33",.use (.copy "(*_9).confirm" .u64))]

def checkFlow : IO Unit := do
  for (pc,test) in [(1,Test.variant "_6"),(2,.value ("copy " ++ original ++ "len")),
      (8,.value "move _16"),(9,.value "move _22")] do
    let some (some block) := fn_spelling[pc]? | throw (IO.userError s!"missing bb{pc}")
    let .switch actual .. := block.exit | throw (IO.userError s!"missing switch at bb{pc}")
    unless actual == test do throw (IO.userError s!"unexpected test at bb{pc}")
  sequences "borrow name" fn_spelling 4 (fun b => [(1,arm (b 0) "Original" "Wrapped"),
      (2,arm (b 1) "0usize" "*"),(8,bit (b 2)),(9,bit (b 3))])
    (fun b => ["name"] ++ if b 0 then
        (if b 1 then ["empty"] else ["range","slice"])
      else ["file","wrapped"] ++ (if b 2 then ["compare"] else []) ++
        if b 2 && !b 3 then ["panic"] else ["side"])
    [(0,"::name","name"),(3,"_57 =","empty"),(4,"::index","range"),(5,"_55 =","slice"),
      (6,"::index","file"),(7,"::index","wrapped"),(9,"_22 =","compare"),
      (11,"_25 =","panic"),(12,"_32 =","side")] {stop := [11,13]} [1,2,8,9]

def checkInputs : IO Unit := do
  rejectChanges data_fn_spelling empty [
    (0,"_4",.use (.move "_2.2" .other)),(0,"_7",.other "&(*_4)"),(3,"_57",.array [.int .u8 0]),
    (3,"_35",.other "unsize_cast<&'105 [u8], 1usize>(move _36)"),
    (3,"_0",.construct "()" none [.move "_36" .other,.move "_38" .u64])]
  rejectChanges data_fn_spelling borrow [
    (4,"_39",.use (.copy "_3" .usize)),(4,"_43",.use (.copy "(*_5).1" .u32)),
    (4,"_41",.other "&(*(*(*_4)).symbols)[copy _3]"),
    (4,"_45",.use (.copy "(*_41).st_size" .u32)),
    (4,"_48",.other "&(*(*(*_4)).strtab) with_metadata(read (*(*_4)).symbols.metadata)"),
    (4,"_50",.use (.copy "_42" .usize)),(4,"_52",.use (.copy "_42" .usize)),
    (4,"_53",.use (.copy "_42" .usize)),
    (4,"_54",.binary (.add .panic) (.copy "_52" .usize) (.copy "_52" .usize)),
    (4,"_49",range "_51" "_50"),(4,"_49",range "_50" "_53"),
    (4,"_47",.call "core::slice::{[T]}::get_unchecked" [.move "_48" .other,.move "_49" .other]),
    (5,"_46",.other "&(*_48) with_metadata(read _48.metadata)"),
    (5,"_55",.other "&(*_46) with_metadata(read _48.metadata)"),(5,"_56",.use (.copy "_34" .u64))]
  rejectChanges data_fn_spelling wrapped [
    (6,"_12",index "_13" "_15"),(7,"_10",index "_11" "_14"),(9,"_19",.other "&(*_9).sym"),
    (9,"_22",.binary .ne (.move "_23" .u32) (.move "_24" .u32)),
    (12,"_32",.other "&(*_9)"),(12,"_33",.use (.copy "_40" .u64))]

end ShardSpelling

def main : IO Unit := do
  ShardSpelling.checkFlow
  ShardSpelling.checkInputs
  IO.println "Checked empty names, ELF string ranges and wrapped name lookups."
