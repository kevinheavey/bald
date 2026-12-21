import Decision
import Operands
import Control_bald_resolve_shards

/-! The ready bit is set only after writing a fresh global. An
already-set bit leads to an initialized borrow of that same slot.
At the end of the file loop the count determines the exposed prefix. -/
open Aeneas.Control Aeneas.Control.Data Observe Control_bald_resolve_shards
namespace ShardInit

private def ready (op : String) (args : List Arg) :=
  Rhs.call ("bald_resolve_shard_state::{bald_resolve_shard_state::InitializedGlobals}::" ++ op) args

private def localIndex (v : String) :=
  Rhs.call "bald_resolve_shard_state::{bald_resolve_shard_state::ShardGlobalId}::index" [.move v .other]

private def region (t : Table) := writes t [
  (0,"_6",.use (.move "_3.1.0.1" .other)),
  (5,"_23",.other "&(*_6) with_metadata(read _6.metadata)"),
  (5,"_22",.call "core::slice::{[T]}::len" [.move "_23" .other]),
  (6,"_21",ready "new" [.move "_22" .usize]),
  (7,"_25",.other "&(*_6) with_metadata(read _6.metadata)"),
  (7,"_24",.call "core::slice::{[T]}::len" [.move "_25" .other]),
  (114,"_130",.use (.copy "_119" .other)),(114,"_129",localIndex "_130"),
  (115,"_131",.use (.copy "_24" .usize)),
  (115,"_128",.binary .lt (.move "_129" .usize) (.move "_131" .usize)),
  (115,"_134",.use (.copy "_119" .other)),(115,"_133",localIndex "_134"),
  (116,"_132",.other "&mut (*_6)[copy _133]"),(116,"_137",.other "&_21"),
  (116,"_138",.use (.copy "_119" .other)),(116,"_136",ready "missing" [.move "_137" .other,.move "_138" .other])]

-- Ignore the instantiated borrow lifetimes on the name closure and tuples.
private def arguments (t : Table) : Bool :=
  match at? t 118 "_142", at? t 118 "_140", at? t 125 "_101" with
  | some (.construct _ none args), some (.call op call), some (.construct _ none pair) =>
    args == [.move "_143" .usize,.move "_144" .other,.move "_145" .other] &&
    op.contains " for bald_resolve_shards::resolve_mid_exclusions::{closure#5}<" &&
    op.endsWith "::call" && call == [.move "_141" .other,.move "_142" .other] &&
    pair == [.move "_155" .other,.move "_156" .other]
  | _, _, _ => false

private def firstWrite (t : Table) := arguments t && writes t [
  (118,"_141",.other "&(*(*_1)._8)"),(118,"_143",.use (.copy "_46" .usize)),
  (118,"_144",.other "&(*_47)"),(118,"_145",.other "&(*_86)"),
  (119,"_139",.use (.copy "_140.0" .other)),(119,"_147",.other "&two-phase-mut (*_132)"),
  (119,"_149",.other "&(*_139) with_metadata(read _139.metadata)"),
  (119,"_148",.call "bald_resolve_types::{bald_resolve_types::Global<'link>}::undefined" [.move "_149" .other]),
  (120,"_146",.call "core::mem::maybe_uninit::{core::mem::maybe_uninit::MaybeUninit<T>}::write"
    [.move "_147" .other,.move "_148" .other]),
  (121,"_151",.other "&two-phase-mut _21"),(121,"_152",.use (.copy "_119" .other)),
  (121,"_150",ready "mark" [.move "_151" .other,.move "_152" .other]),
  (122,"_135",.use (.move "_146" .other)),
  (123,"_154",.other "&two-phase-mut (*_132)"),
  (123,"_153",.call "core::mem::maybe_uninit::{core::mem::maybe_uninit::MaybeUninit<T>}::assume_init_mut"
    [.move "_154" .other]),
  (124,"_135",.other "&mut (*_153)"),
  (125,"_155",.use (.copy "_119" .other)),(125,"_156",.use (.move "_135" .other)),
  (125,"_99",.use (.copy "_101.0" .other)),(125,"_100",.use (.move "_101.1" .other)),
  (125,"_158",.other "&(*_100)"),
  (125,"_157",.call "bald_resolve_types::{bald_resolve_types::Global<'link>}::name" [.move "_158" .other])]

private def expose (t : Table) : Bool := Id.run do
  let some (.construct _ none pair) := at? t 22 "_427" | return false
  return pair == [.move "_428" .other,.move "_429" .other] && writes t [
    (20,"_425",.other "&_21"),(20,"_424",ready "count" [.move "_425" .other]),
    (22,"_428",.other "&_424"),(22,"_429",.other "&_24"),
    (22,"_430",.use (.copy "_427.0" .other)),(22,"_431",.use (.copy "_427.1" .other)),
    (22,"_433",.use (.copy "(*_430)" .usize)),(22,"_434",.use (.copy "(*_431)" .usize)),
    (22,"_432",.binary .eq (.move "_433" .usize) (.move "_434" .usize)),
    (25,"_446",.other "&mut (*_6) with_metadata(read _6.metadata)"),
    (25,"_448",.use (.copy "_424" .usize)),
    (25,"_447",.construct "core::ops::range::RangeTo<usize>" none [.move "_448" .usize]),
    (25,"_445",.call "core::slice::index::{impl core::ops::index::IndexMut<I, Clause0_Output> for [T]}::index_mut"
      [.move "_446" .other,.move "_447" .other]),
    (26,"_444",.other "&two-phase-mut (*_445) with_metadata(read _445.metadata)"),
    (26,"_443",.call "core::mem::maybe_uninit::{[core::mem::maybe_uninit::MaybeUninit<T>]}::assume_init_mut"
      [.move "_444" .other])]

def checkFlow : IO Unit := do
  for (pc,test) in [(117,Test.value "move _136"),(21,.value "move _426"),(22,.value "move _432")] do
    let some (some block) := fn_publish[pc]? | throw (IO.userError s!"missing bb{pc}")
    let .switch actual .. := block.exit | throw (IO.userError s!"missing switch at bb{pc}")
    unless actual == test do throw (IO.userError s!"unexpected test at bb{pc}")
  check "allocate" fn_publish [["size","new","length","files"]]
    [(5,"::len","size"),(6,"::new","new"),(7,"::len","length"),(14,"::iter","files")] []
    {entry := 5,stop := [14]}
  sequences "first visit" fn_publish 1 (fun b => [(117,bit (b 0))])
    (fun b => ["index","bounds","test"] ++
      (if b 0 then ["spelling","undefined","write","mark"] else ["borrow"]) ++ ["name"])
    [(114,"::index","index"),(115,"assert(move _128 == true)","bounds"),(116,"::missing","test"),
      (118,"{closure#5}","spelling"),(119,"::undefined","undefined"),(120,"::write","write"),
      (121,"::mark","mark"),(123,"::assume_init_mut","borrow"),(125,"::name","name")]
    {entry := 114,stop := [125]} [117]
  sequences "initialized prefix" fn_publish 2 (fun b => [(21,bit (b 0)),(22,bit (b 1))])
    (fun b => ["count"] ++ (if b 0 then ["compare"] else []) ++
      if b 0 && !b 1 then ["panic"] else ["slice","borrow"])
    [(20,"::count","count"),(22,"_432 =","compare"),(24,"_435 =","panic"),
      (25,"::index_mut","slice"),(26,"::assume_init_mut","borrow")]
    {entry := 20,stop := [24,26]} [21,22]

def checkInputs : IO Unit := do
  rejectChanges data_fn_publish region [
    (0,"_6",.use (.move "_3.1.1" .other)),(6,"_21",ready "new" [.int .usize 0]),
    (115,"_131",.use (.copy "_22" .usize)),
    (115,"_128",.binary .le (.move "_129" .usize) (.move "_131" .usize)),
    (116,"_132",.other "&mut (*_6)[copy _95]"),(116,"_138",.use (.copy "_102" .other))]
  rejectChanges data_fn_publish firstWrite [
    (118,"_143",.use (.copy "_4" .usize)),(118,"_145",.other "&(*_93)"),
    (118,"_142",.construct "()" none [.move "_143" .usize,.move "_145" .other,.move "_144" .other]),
    (119,"_139",.use (.copy "_140.1" .other)),(119,"_147",.other "&two-phase-mut (*_6)"),
    (121,"_151",.other "&two-phase-mut _24"),(121,"_152",.use (.copy "_102" .other)),
    (122,"_135",.use (.move "_132" .other)),(123,"_154",.other "&two-phase-mut (*_6)"),
    (124,"_135",.other "&mut (*_132)"),(125,"_156",.use (.move "_132" .other))]
  rejectChanges data_fn_publish expose [
    (20,"_425",.other "&_24"),(22,"_428",.other "&_24"),(22,"_429",.other "&_424"),
    (22,"_432",.binary .ne (.move "_433" .usize) (.move "_434" .usize)),
    (25,"_448",.use (.copy "_24" .usize)),(26,"_444",.other "&two-phase-mut (*_6)")]

end ShardInit

def main : IO Unit := do
  ShardInit.checkFlow
  ShardInit.checkInputs
  IO.println "Checked first writes, ready marks, later borrows and the initialized prefix."
