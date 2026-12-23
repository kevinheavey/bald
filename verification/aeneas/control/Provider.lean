import Decision
import Operands
import DynSelectMir
import Control_bald_dso_selection_policy
import Control_bald_layout_dyn_common
import Control_bald_layout_dyn_loader
import Control_bald_layout_dyn_strings
import Control_bald_dso_definitions
import Control_bald_dynamic
import Control_bald_elf_types

/-! Check provider order, reference fallback and version filtering on the
compiled paths. Membership, equality and iterator results are parameters. -/
open Observe Aeneas.Control.Data Relr.Dynamic.Select
open Control_bald_dso_selection_policy Control_bald_dso_definitions
open Control_bald_layout_dyn_common Control_bald_layout_dyn_loader
open Control_bald_layout_dyn_strings Control_bald_dynamic Control_bald_elf_types
namespace Provider
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def tests (table : Table) := writes table [
  (1,"_8",.use (.copy "_4" .bool)),
  (7,"_17",.use (.copy "_4" .bool)),
  (5,"_14",.use (.copy "_5" .other)),
  (5,"_15",.use (.copy "_6" .u8)),
  (5,"_16",.use (.copy "_7" .u64)),
  (27,"_45",.use (.copy "(*_40).7" .u64))]

def hasType (t : Table) := writes t [
  (0,"_4",.use (.copy "(*_3)" .u8)),
  (0,"_0",.binary .ne (.move "_4" .u8) (.read "bald_elf_types::STT_NOTYPE" .u8))]

/-- An @ separates a default version only if the byte after it is another. -/
def separator (t : Table) : Bool := Id.run do
  let some (.use (.read promoted .other)) := at? t 1 "_12" | return false
  let some (.construct _ (some 1) [.move "_2" .other]) := at? data_fn_separator 0 "_1" | return false
  return ("bald_dynamic::{bald_dynamic::SharedObject<'link>}::default_version::" ++
      "{closure}::{promoted_const}<").toList.isPrefixOf promoted.toList &&
    writes data_fn_separator [(0,"_4",.use (.int .u8 64)),(0,"_3",.other "&_4"),
      (0,"_2",.other "&(*_3)"),(0,"_0",.other "&_1")] &&
    writes t [
      (0,"_3",.use (.move "_2.0" .other)),(0,"_4",.use (.copy "(*_3)" .usize)),
      (0,"_7",.other "&(*(*_1)._0) with_metadata(read (*_1)._0.metadata)"),
      (0,"_9",.use (.copy "_4" .usize)),
      (0,"_10",.binary (.add .panic) (.copy "_9" .usize) (.int .usize 1)),(0,"_8",.use (.move "_10" .usize)),
      (0,"_6",.call "core::slice::{[T]}::get" [.move "_7" .other,.move "_8" .usize]),
      (1,"_5",.other "&_6"),(1,"_11",.other "&(*_12)"),
      (1,"_0",.call "core::option::{impl core::cmp::PartialEq<core::option::Option<T>> for core::option::Option<T>}::eq"
        [.move "_5" .other,.move "_11" .other])]

theorem predicates :
    separator data_fn_defaultVersion0Mut &&
    tests data_fn_selectProvider && hasType data_fn_typed &&
    writes data_fn_sttNoType [(0,"_0",.use (.int .u8 0))] &&
    writes data_fn_refs [(0,"_4",.use (.copy "(*(*_1)._0)" .bool)),(0,"_0",.not (.move "_4" .bool))] &&
    writes data_fn_versionFilter [(6,"_21",.use (.copy "(*(*_1)._1)" .bool)),
      (7,"_22",.use (.copy "(*_18).18" .bool)),(8,"_23",.use (.copy "(*_18).21" .bool))] := by
  decide +kernel

def providers : IO Unit := do
  require fn_identities [(2,"::enumerate"),(3,"::map"),(4,"::collect")]
  require fn_identities0Mut [(0,"::as_slice"),(1,"::entry"),(3,"::or_insert")]
  require fn_retained [(9,"::contains"),(13,"::any")]
  require fn_retainedDirect0Mut [(0,"::index"),(1,"::eq")]
  sequences "first used SONAME" fn_retained 2
    (fun b => [(10,bit (b 0)),(14,bit (b 1))])
    (fun b => if Mir.retain (b 0) (b 1) then [true] else [])
    [(16,"::push",true)] {entry := 9,stop := [19]} [10,14]
  require fn_selectProvider [(1,"::Dynamic).source"),(2,"::dso"),(3,"::is_some_and"),
    (8,"::strong_reference"),(9,"::is_none"),(11,"::dso"),(12,"::is_some_and"),
    (14,"::unresolved_type"),(21,"::map"),(22,"_35 = move _29"),(23,"::first_definition"),
    (26,"::import_type"),(29,"::filter"),(30,"::find_map"),(31,"::unwrap_or_else"),(32,"::UNRESOLVED")]
  require fn_selectedMetadata0Once [(0,"::contains")]
  require fn_selectedMetadata1Once [(0,"::contains"),(1,"~(move _4)")]
  decisions "retained provider" fn_selectProvider 5
    (fun b => [(0,arm (b 0) "Dynamic" "*"),(1,bit (b 1)),(4,bit (b 3)),
      (7,bit (b 1)),(10,bit (!(b 2))),(13,bit (b 4))])
    (fun b => Mir.route (b 0) (b 1) (b 2) (b 3) (b 4))
    [(5,"move _14",.original),(15,"::UNRESOLVED",.drop),(20,"::iter",.search)]
    {stop := [20,33]} [0,1,4,7,10,13]
  decisions "lookup" fn_selectProvider 1 (fun b => [(24,arm (b 0) "Some" "*")])
    (fun b => Mir.hit (b 0)) [(25,"::provider",true),(28,"::iter",false)]
    {entry := 21} [24]
  rejectChanges data_fn_selectProvider tests [(1,"_8",.use (.bool false)),(7,"_17",.use (.bool true))]
  require fn_selectedMetadata2Mut [(0,"_5 = copy _4"),(0,"::index"),(1,"(*(*_1)._0)[copy _7]"),
    (1,"(move _5, move _6)")]
  -- The search hashes the name once and stops at the first library that defines it.
  require fn_firstDefinition [(0,"::gnu_hash"),(1,"(const 64u8, move _8)"),(2,"::is_some"),
    (3,"into_iter"),(4,"_14 = &_3"),(4,"_15 = &_5"),(4,"::find_map")]
  require fn_firstMatch [(0,"_10 = &(*(*_1)._1)"),(0,"::get_with"),(1,"_14 = copy _6"),
    (1,"_16 = &(*(*_1)._2)"),(1,"::or_else"),(4,"_23 = move _4"),(4,"_24 = copy (*_11)")]
  decisions "library defines the name" fn_firstMatch 1 (fun b => [(3,residual (!(b 0)))]) (· 0)
    [(5,"Some { _0: move _22 }",true),(10,"::from_residual",false)] {} [3]
  require fn_firstHash [(0,"copy (*_1._0)")]
  require fn_firstOrElse [(0,"_4 = copy (*_1._0)"),(0,"::then<"),(1,"::flatten")]
  require fn_firstVersion [(0,"::default_version")]
  require fn_definition [(0,"::get"),(1,"::or_else")]
  require fn_definition0Once [(0,"::default_version")]
  require fn_defaultVersion [(0,"::memchr_iter<"),(0,"(const 64u8, move _8)"),(1,"::find<"),(5,"::get"),
    (9,"::eq"),(10,"::then_some")]
  check "second separator" fn_defaultVersion0Mut [["next","at?"]] [(0,"::get<","next"),(1,"::eq<","at?")]
  rejectChanges data_fn_defaultVersion0Mut separator [
    (0,"_10",.binary (.add .panic) (.copy "_9" .usize) (.int .usize 2)),(0,"_4",.use (.int .usize 0)),
    (1,"_5",.other "&_7")]

def fallback : IO Unit := do
  require fn_importType [(0,"== read bald_elf_types::STT_GNU_IFUNC")]
  for k in [:256] do
    check "import type" fn_importType [[Mir.importType k]]
      [(1,"::STT_FUNC",2),(2,".sym_type",k)] [] {choices := [[(0,bit (k == 10))]]}
  let bad ← swapped fn_importType 0
  if let some ws := words bad {choices := [[(0,"true")]]} [(1,"::STT_FUNC",2),(2,".sym_type",10)] [] then
    if same ws [[Mir.importType 10]] then throw (IO.userError "import type branch ignored")
  require fn_selectedMetadata4Mut [(2,"::iter"),(3,"::find_map")]
  require fn_needed [(0,"::Needed")]
  require fn_accept [(0,".kind"),(0,"::ne"),(2,".name"),(3,"::eq"),(6,"::then_some"),(7,"::filter")]
  for lld in [true,false] do
    unless Mir.refs lld == !lld do throw (IO.userError "reference filter")
  for ty in [0,1,255] do
    for eq in [false,true] do
      decisions "reference type" fn_accept 1 (fun b => [(1,bit (!(b 0)))])
        (fun b => Mir.accept (b 0) eq ty)
        [(3,"::eq",eq && ty != 0),(5,"const false",false)] {}
        (if eq && ty != 0 then [1] else [])
  rejectChanges data_fn_typed hasType [
    (0,"_0",.binary .eq (.move "_4" .u8) (.read "bald_elf_types::STT_NOTYPE" .u8))]
  require fn_versionFilter [(13,"::definition"),(14,"::and_then"),(15,"::map")]
  decisions "require version" fn_versionFilter 3
    (fun b => [(6,bit (b 0)),(7,bit (b 1)),(8,bit (b 2))])
    (fun b => Mir.version (b 0) (b 1) (b 2))
    [(9,"None",false),(10,"::index",true)] {entry := 6} [6,7,8]

end Provider

def main : IO Unit := do
  Provider.providers
  Provider.fallback
  IO.println "Checked retained providers, fallback references, import types and version requirements."
