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
  (112,"_129",.use (.copy "_118" .other)),(112,"_128",localIndex "_129"),
  (113,"_130",.use (.copy "_24" .usize)),
  (113,"_127",.binary .lt (.move "_128" .usize) (.move "_130" .usize)),
  (113,"_133",.use (.copy "_118" .other)),(113,"_132",localIndex "_133"),
  (114,"_131",.other "&mut (*_6)[copy _132]"),(114,"_136",.other "&_21"),
  (114,"_137",.use (.copy "_118" .other)),(114,"_135",ready "missing" [.move "_136" .other,.move "_137" .other])]

-- Ignore the instantiated borrow lifetimes on the name closure and tuples.
private def arguments (t : Table) : Bool :=
  match at? t 116 "_141", at? t 116 "_139", at? t 123 "_102" with
  | some (.construct _ none args), some (.call op call), some (.construct _ none pair) =>
    args == [.move "_142" .usize,.move "_143" .other,.move "_144" .other] &&
    op.contains " for bald_resolve_shards::resolve_mid_exclusions::{closure#5}<" &&
    op.endsWith "::call" && call == [.move "_140" .other,.move "_141" .other] &&
    pair == [.move "_154" .other,.move "_155" .other]
  | _, _, _ => false

private def firstWrite (t : Table) := arguments t && writes t [
  (116,"_140",.other "&(*(*_1)._8)"),(116,"_142",.use (.copy "_46" .usize)),
  (116,"_143",.other "&(*_47)"),(116,"_144",.other "&(*_86)"),
  (117,"_138",.use (.copy "_139.0" .other)),(117,"_146",.other "&two-phase-mut (*_131)"),
  (117,"_148",.other "&(*_138) with_metadata(read _138.metadata)"),
  (117,"_147",.call "bald_resolve_types::{bald_resolve_types::Global<'link>}::undefined" [.move "_148" .other]),
  (118,"_145",.call "core::mem::maybe_uninit::{core::mem::maybe_uninit::MaybeUninit<T>}::write"
    [.move "_146" .other,.move "_147" .other]),
  (119,"_150",.other "&two-phase-mut _21"),(119,"_151",.use (.copy "_118" .other)),
  (119,"_149",ready "mark" [.move "_150" .other,.move "_151" .other]),
  (120,"_134",.use (.move "_145" .other)),
  (121,"_153",.other "&two-phase-mut (*_131)"),
  (121,"_152",.call "core::mem::maybe_uninit::{core::mem::maybe_uninit::MaybeUninit<T>}::assume_init_mut"
    [.move "_153" .other]),
  (122,"_134",.other "&mut (*_152)"),
  (123,"_154",.use (.copy "_118" .other)),(123,"_155",.use (.move "_134" .other)),
  (123,"_100",.use (.copy "_102.0" .other)),(123,"_101",.use (.move "_102.1" .other)),
  (123,"_157",.other "&(*_101)"),
  (123,"_156",.call "bald_resolve_types::{bald_resolve_types::Global<'link>}::name" [.move "_157" .other])]

private def expose (t : Table) : Bool := Id.run do
  let some (.construct _ none pair) := at? t 22 "_426" | return false
  return pair == [.move "_427" .other,.move "_428" .other] && writes t [
    (20,"_424",.other "&_21"),(20,"_423",ready "count" [.move "_424" .other]),
    (22,"_427",.other "&_423"),(22,"_428",.other "&_24"),
    (22,"_429",.use (.copy "_426.0" .other)),(22,"_430",.use (.copy "_426.1" .other)),
    (22,"_432",.use (.copy "(*_429)" .usize)),(22,"_433",.use (.copy "(*_430)" .usize)),
    (22,"_431",.binary .eq (.move "_432" .usize) (.move "_433" .usize)),
    (25,"_445",.other "&mut (*_6) with_metadata(read _6.metadata)"),
    (25,"_447",.use (.copy "_423" .usize)),
    (25,"_446",.construct "core::ops::range::RangeTo<usize>" none [.move "_447" .usize]),
    (25,"_444",.call "core::slice::index::{impl core::ops::index::IndexMut<I, Clause0_Output> for [T]}::index_mut"
      [.move "_445" .other,.move "_446" .other]),
    (26,"_443",.other "&two-phase-mut (*_444) with_metadata(read _444.metadata)"),
    (26,"_442",.call "core::mem::maybe_uninit::{[core::mem::maybe_uninit::MaybeUninit<T>]}::assume_init_mut"
      [.move "_443" .other])]

def checkFlow : IO Unit := do
  for (pc,test) in [(115,Test.value "move _135"),(21,.value "move _425"),(22,.value "move _431")] do
    let some (some block) := fn_publish[pc]? | throw (IO.userError s!"missing bb{pc}")
    let .switch actual .. := block.exit | throw (IO.userError s!"missing switch at bb{pc}")
    unless actual == test do throw (IO.userError s!"unexpected test at bb{pc}")
  check "allocate" fn_publish [["size","new","length","files"]]
    [(5,"::len","size"),(6,"::new","new"),(7,"::len","length"),(14,"::iter","files")] []
    {entry := 5,stop := [14]}
  sequences "first visit" fn_publish 1 (fun b => [(115,bit (b 0))])
    (fun b => ["index","bounds","test"] ++
      (if b 0 then ["spelling","undefined","write","mark"] else ["borrow"]) ++ ["name"])
    [(112,"::index","index"),(113,"assert(move _127 == true)","bounds"),(114,"::missing","test"),
      (116,"{closure#5}","spelling"),(117,"::undefined","undefined"),(118,"::write","write"),
      (119,"::mark","mark"),(121,"::assume_init_mut","borrow"),(123,"::name","name")]
    {entry := 112,stop := [123]} [115]
  sequences "initialized prefix" fn_publish 2 (fun b => [(21,bit (b 0)),(22,bit (b 1))])
    (fun b => ["count"] ++ (if b 0 then ["compare"] else []) ++
      if b 0 && !b 1 then ["panic"] else ["slice","borrow"])
    [(20,"::count","count"),(22,"_431 =","compare"),(24,"_434 =","panic"),
      (25,"::index_mut","slice"),(26,"::assume_init_mut","borrow")]
    {entry := 20,stop := [24,26]} [21,22]

def checkInputs : IO Unit := do
  rejectChanges data_fn_publish region [
    (0,"_6",.use (.move "_3.1.1" .other)),(6,"_21",ready "new" [.int .usize 0]),
    (113,"_130",.use (.copy "_22" .usize)),
    (113,"_127",.binary .le (.move "_128" .usize) (.move "_130" .usize)),
    (114,"_131",.other "&mut (*_6)[copy _96]"),(114,"_137",.use (.copy "_103" .other))]
  rejectChanges data_fn_publish firstWrite [
    (116,"_142",.use (.copy "_4" .usize)),(116,"_144",.other "&(*_93)"),
    (116,"_141",.construct "()" none [.move "_142" .usize,.move "_144" .other,.move "_143" .other]),
    (117,"_138",.use (.copy "_139.1" .other)),(117,"_146",.other "&two-phase-mut (*_6)"),
    (119,"_150",.other "&two-phase-mut _24"),(119,"_151",.use (.copy "_103" .other)),
    (120,"_134",.use (.move "_131" .other)),(121,"_153",.other "&two-phase-mut (*_6)"),
    (122,"_134",.other "&mut (*_131)"),(123,"_155",.use (.move "_131" .other))]
  rejectChanges data_fn_publish expose [
    (20,"_424",.other "&_24"),(22,"_427",.other "&_24"),(22,"_428",.other "&_423"),
    (22,"_431",.binary .ne (.move "_432" .usize) (.move "_433" .usize)),
    (25,"_447",.use (.copy "_24" .usize)),(26,"_443",.other "&two-phase-mut (*_6)")]

end ShardInit

def main : IO Unit := do
  ShardInit.checkFlow
  ShardInit.checkInputs
  IO.println "Checked first writes, ready marks, later borrows and the initialized prefix."
