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
  (114,"_124",.use (.copy "_113" .other)),(114,"_123",localIndex "_124"),
  (115,"_125",.use (.copy "_24" .usize)),
  (115,"_122",.binary .lt (.move "_123" .usize) (.move "_125" .usize)),
  (115,"_128",.use (.copy "_113" .other)),(115,"_127",localIndex "_128"),
  (116,"_126",.other "&mut (*_6)[copy _127]"),(116,"_131",.other "&_21"),
  (116,"_132",.use (.copy "_113" .other)),(116,"_130",ready "missing" [.move "_131" .other,.move "_132" .other])]

-- Ignore the instantiated borrow lifetimes on the name closure and tuples.
private def arguments (t : Table) : Bool :=
  match at? t 118 "_136", at? t 118 "_134", at? t 125 "_97" with
  | some (.construct _ none args), some (.call op call), some (.construct _ none pair) =>
    args == [.move "_137" .usize,.move "_138" .other,.move "_139" .other] &&
    op.contains " for bald_resolve_shards::resolve_mid_exclusions::{closure#5}<" &&
    op.endsWith "::call" && call == [.move "_135" .other,.move "_136" .other] &&
    pair == [.move "_149" .other,.move "_150" .other]
  | _, _, _ => false

private def firstWrite (t : Table) := arguments t && writes t [
  (118,"_135",.other "&(*(*_1)._8)"),(118,"_137",.use (.copy "_43" .usize)),
  (118,"_138",.other "&(*_44)"),(118,"_139",.other "&(*_83)"),
  (119,"_133",.use (.copy "_134.0" .other)),(119,"_141",.other "&two-phase-mut (*_126)"),
  (119,"_143",.other "&(*_133) with_metadata(read _133.metadata)"),
  (119,"_142",.call "bald_resolve_types::{bald_resolve_types::Global<'link>}::undefined" [.move "_143" .other]),
  (120,"_140",.call "core::mem::maybe_uninit::{core::mem::maybe_uninit::MaybeUninit<T>}::write"
    [.move "_141" .other,.move "_142" .other]),
  (121,"_145",.other "&two-phase-mut _21"),(121,"_146",.use (.copy "_113" .other)),
  (121,"_144",ready "mark" [.move "_145" .other,.move "_146" .other]),
  (122,"_129",.use (.move "_140" .other)),
  (123,"_148",.other "&two-phase-mut (*_126)"),
  (123,"_147",.call "core::mem::maybe_uninit::{core::mem::maybe_uninit::MaybeUninit<T>}::assume_init_mut"
    [.move "_148" .other]),
  (124,"_129",.other "&mut (*_147)"),
  (125,"_149",.use (.copy "_113" .other)),(125,"_150",.use (.move "_129" .other)),
  (125,"_95",.use (.copy "_97.0" .other)),(125,"_96",.use (.move "_97.1" .other))]

private def expose (t : Table) : Bool := Id.run do
  let some (.construct _ none pair) := at? t 20 "_265" | return false
  return pair == [.move "_266" .other,.move "_267" .other] && writes t [
    (18,"_263",.other "&_21"),(18,"_262",ready "count" [.move "_263" .other]),
    (20,"_266",.other "&_262"),(20,"_267",.other "&_24"),
    (20,"_268",.use (.copy "_265.0" .other)),(20,"_269",.use (.copy "_265.1" .other)),
    (20,"_271",.use (.copy "(*_268)" .usize)),(20,"_272",.use (.copy "(*_269)" .usize)),
    (20,"_270",.binary .eq (.move "_271" .usize) (.move "_272" .usize)),
    (23,"_284",.other "&mut (*_6) with_metadata(read _6.metadata)"),
    (23,"_286",.use (.copy "_262" .usize)),
    (23,"_285",.construct "core::ops::range::RangeTo<usize>" none [.move "_286" .usize]),
    (23,"_283",.call "core::slice::index::{impl core::ops::index::IndexMut<I, Clause0_Output> for [T]}::index_mut"
      [.move "_284" .other,.move "_285" .other]),
    (24,"_282",.other "&two-phase-mut (*_283) with_metadata(read _283.metadata)"),
    (24,"_281",.call "core::mem::maybe_uninit::{[core::mem::maybe_uninit::MaybeUninit<T>]}::assume_init_mut"
      [.move "_282" .other])]

def checkFlow : IO Unit := do
  for (pc,test) in [(117,Test.value "move _130"),(19,.value "move _264"),(20,.value "move _270")] do
    let some (some block) := fn_publish[pc]? | throw (IO.userError s!"missing bb{pc}")
    let .switch actual .. := block.exit | throw (IO.userError s!"missing switch at bb{pc}")
    unless actual == test do throw (IO.userError s!"unexpected test at bb{pc}")
  check "allocate" fn_publish [["size","new","length","files"]]
    [(5,"::len","size"),(6,"::new","new"),(7,"::len","length"),(12,"::iter","files")] []
    {entry := 5,stop := [12]}
  sequences "first visit" fn_publish 1 (fun b => [(117,bit (b 0))])
    (fun b => ["index","bounds","test"] ++
      (if b 0 then ["spelling","undefined","write","mark"] else ["borrow"]) ++ ["visit"])
    [(114,"::index","index"),(115,"assert(move _122 == true)","bounds"),(116,"::missing","test"),
      (118,"{closure#5}","spelling"),(119,"::undefined","undefined"),(120,"::write","write"),
      (121,"::mark","mark"),(123,"::assume_init_mut","borrow"),(125,"bald_resolve_occ::Occ}::name","visit")]
    {entry := 114,stop := [125]} [117]
  sequences "initialized prefix" fn_publish 2 (fun b => [(19,bit (b 0)),(20,bit (b 1))])
    (fun b => ["count"] ++ (if b 0 then ["compare"] else []) ++
      if b 0 && !b 1 then ["panic"] else ["slice","borrow"])
    [(18,"::count","count"),(20,"_270 =","compare"),(22,"_273 =","panic"),
      (23,"::index_mut","slice"),(24,"::assume_init_mut","borrow")]
    {entry := 18,stop := [22,24]} [19,20]

def checkInputs : IO Unit := do
  rejectChanges data_fn_publish region [
    (0,"_6",.use (.move "_3.1.1" .other)),(6,"_21",ready "new" [.int .usize 0]),
    (115,"_125",.use (.copy "_22" .usize)),
    (115,"_122",.binary .le (.move "_123" .usize) (.move "_125" .usize)),
    (116,"_126",.other "&mut (*_6)[copy _91]"),(116,"_132",.use (.copy "_98" .other))]
  rejectChanges data_fn_publish firstWrite [
    (118,"_137",.use (.copy "_4" .usize)),(118,"_139",.other "&(*_90)"),
    (118,"_136",.construct "()" none [.move "_137" .usize,.move "_139" .other,.move "_138" .other]),
    (119,"_133",.use (.copy "_134.1" .other)),(119,"_141",.other "&two-phase-mut (*_6)"),
    (121,"_145",.other "&two-phase-mut _24"),(121,"_146",.use (.copy "_98" .other)),
    (122,"_129",.use (.move "_126" .other)),(123,"_148",.other "&two-phase-mut (*_6)"),
    (124,"_129",.other "&mut (*_126)"),(125,"_150",.use (.move "_126" .other))]
  rejectChanges data_fn_publish expose [
    (18,"_263",.other "&_24"),(20,"_266",.other "&_24"),(20,"_267",.other "&_262"),
    (20,"_270",.binary .ne (.move "_271" .usize) (.move "_272" .usize)),
    (23,"_286",.use (.copy "_24" .usize)),(24,"_282",.other "&two-phase-mut (*_6)")]

end ShardInit

def main : IO Unit := do
  ShardInit.checkFlow
  ShardInit.checkInputs
  IO.println "Checked first writes, ready marks, later borrows and the initialized prefix."
