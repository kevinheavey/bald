import Decision
import Operands
import Control_bald_resolve_shards

/-! Follow a definition after the shard has published its ID and
obtained its mutable global. COMMON supplies size and alignment.
Other definitions use the compact file number and absolute symbol
index. The section cache records a selection only for that source. -/
open Aeneas.Control Aeneas.Control.Data Observe Control_bald_resolve_shards
namespace ShardBinding

private def sym (op arg : String) :=
  Rhs.call ("bald_elf_abi::{bald_elf_abi::Sym}::" ++ op) [.move arg .other]

private def index (arg : String) :=
  Rhs.call "bald_resolve_shard_state::{bald_resolve_shard_state::ShardGlobalId}::index"
    [.move arg .other]

private def captured (t : Table) (pc : Nat) (lhs number : String) (args : List Arg) :=
  match at? t pc lhs with
  | some (.construct ty none xs) =>
      ty.startsWith ("bald_resolve_shards::resolve_mid_exclusions::{closure#7}::{closure#" ++
        number ++ "}<") && xs == args
  | _ => false

private def common (t : Table) :=
  captured t 235 "_293" "3" [.move "_294" .other,.move "_295" .other] &&
  writes t [
    (231,"_283",.other "&(*_93)"),(231,"_282",sym "is_common" "_283"),
    (233,"_28",.use (.bool true)),(233,"_285",.other "&two-phase-mut (*_101)"),
    (233,"_286",.use (.copy "(*_93).st_size" .u64)),(233,"_287",.use (.copy "(*_93).st_value" .u64)),
    (233,"_289",.other "&(*_93)"),(233,"_288",sym "sym_type" "_289"),
    (234,"_290",.other "&two-phase-mut (*_7) with_metadata(read _7.metadata)"),
    (234,"_292",.use (.copy "_100" .other)),(234,"_291",index "_292"),
    (235,"_294",.other "&mut _29"),(235,"_295",.other "&_100"),
    (235,"_284",.call "bald_resolve_binding::select_common_with_sections" [
      .move "_285" .other,.move "_286" .u64,.move "_287" .u64,.move "_288" .u8,
      .move "_290" .other,.move "_291" .usize,.move "_293" .other])]

private def policy (lld multiple : String) :=
  Rhs.construct "bald_resolve_binding::DefinitionPolicy" none [.move lld .bool,.move multiple .bool]

private def source (t : Table) :=
  captured t 240 "_310" "4" [.move "_311" .other,.move "_312" .other] &&
  captured t 240 "_313" "5" [.move "_314" .other,.move "_315" .other] &&
  writes t [
    (237,"_297",.use (.copy "_46" .usize)),(237,"_298",.use (.copy "_91" .usize)),
    (237,"_296",.call "bald_input_types::{bald_input_types::InputSymbolId}::from_usize_unchecked"
      [.move "_297" .usize,.move "_298" .usize]),
    (238,"_300",.other "&two-phase-mut (*_101)"),(238,"_301",.use (.copy "_296" .other)),
    (238,"_303",.other "&(*_93)"),(238,"_302",sym "binding" "_303"),
    (239,"_305",.use (.copy "(*(*_1)._4)" .bool)),(239,"_306",.use (.copy "(*(*_1)._9)" .bool)),
    (239,"_304",policy "_305" "_306"),(239,"_309",.use (.copy "(*(*_47)).origin" .other)),
    (239,"_308",.call "bald_input_origin::{bald_input_origin::Origin}::extraction_order"
      [.move "_309" .other]),
    (240,"_307",.binary .ne (.move "_308" .u32) (.int .u32 0)),
    (240,"_311",.other "&(*(*_47))"),
    (240,"_312",.other "&(*(*_1)._1) with_metadata(read (*_1)._1.metadata)"),
    (240,"_314",.other "&mut _29"),(240,"_315",.other "&_100"),
    (240,"_299",.call "bald_resolve_binding::select" [
      .move "_300" .other,.move "_301" .other,.move "_302" .u8,.move "_304" .other,
      .move "_307" .bool,.move "_310" .other,.move "_313" .other])]

private def selectedSection (t : Table) :=
  captured t 252 "_333" "6" [] &&
  writes t [
    (241,"_317",.other "&two-phase-mut (*_7) with_metadata(read _7.metadata)"),
    (241,"_319",.use (.copy "_100" .other)),(241,"_318",index "_319"),
    (242,"_316",.call "core::slice::{[T]}::get_mut" [.move "_317" .other,.move "_318" .usize]),
    (244,"_320",.use (.move "(_316 as variant core::option::Option::Some)._0" .other)),
    (245,"_325",.other "&((*_101).2 as variant bald_resolve_types::Definition::Section)._0"),
    (245,"_327",.other "&(*_325)"),(245,"_328",.other "&_296"),
    (245,"_326",.call ("bald_input_types::{impl core::cmp::PartialEq<bald_input_types::" ++
      "InputSymbolId> for bald_input_types::InputSymbolId}::eq") [.move "_327" .other,.move "_328" .other]),
    (247,"_321",.use (.bool true)),(249,"_321",.use (.bool false)),
    (251,"_331",.other "&(*(*_47))"),(251,"_332",.use (.copy "_91" .usize)),
    (251,"_330",.call "bald_input_types::{bald_input_types::ObjectFile<'link>}::sym_real_section"
      [.move "_331" .other,.move "_332" .usize]),
    (252,"_329",.call "core::option::{core::option::Option<T>}::map_or"
      [.move "_330" .other,.int .u32 0,.move "_333" .other]),
    (253,"(*_320)",.use (.move "_329" .u32))]

def checkFlow : IO Unit := do
  for (pc,test) in [(232,Test.value "move _282"),(243,.variant "_316"),
      (244,.variant "(*_101).2"),(246,.value "move _326"),(250,.value "move _321")] do
    let some (some block) := fn_publish[pc]? | throw (IO.userError s!"missing bb{pc}")
    let .switch actual .. := block.exit | throw (IO.userError s!"missing switch at bb{pc}")
    unless actual == test do throw (IO.userError s!"unexpected test at bb{pc}")
  sequences "binding" fn_publish 1 (fun b => [(232,bit (b 0))])
    (fun b => ["common?"] ++ if b 0 then ["type","slot","common"]
      else ["source","binding","order","select"])
    [(231,"::is_common","common?"),(233,"::sym_type","type"),(234,"::index","slot"),
      (235,"::select_common_with_sections","common"),(237,"::from_usize_unchecked","source"),
      (238,"::binding","binding"),(239,"::extraction_order","order"),
      (240,"::select","select")]
    {entry := 231,stop := [241,284]} [232]
  sequences "selected section" fn_publish 3
    (fun b => [(243,arm (b 0) "Some" "*"),(244,arm (b 1) "Section" "*"),
      (246,bit (b 2)),(250,bit (b 1 && b 2))])
    (fun b => ["index","slot"] ++ if !b 0 then [] else
      (if b 1 then ["same?"] else []) ++
      if b 1 && b 2 then ["yes","section","encode","store"] else ["no"])
    [(241,"::index","index"),(242,"::get_mut","slot"),(245,"::eq","same?"),
      (247,"const true","yes"),(249,"const false","no"),(251,"::sym_real_section","section"),
      (252,"::map_or","encode"),(253,"move _329","store")]
    {entry := 241,stop := [256]} [243,244,246,250]

def checkInputs : IO Unit := do
  rejectChanges data_fn_publish common [
    (231,"_282",sym "is_undef" "_283"),(233,"_285",.other "&two-phase-mut (*_6)"),
    (233,"_286",.use (.copy "(*_93).st_value" .u64)),(233,"_287",.use (.copy "(*_93).st_size" .u64)),
    (233,"_288",sym "binding" "_289"),(234,"_292",.use (.copy "_118" .other)),
    (235,"_295",.other "&_118")]
  rejectChanges data_fn_publish source [
    (237,"_297",.use (.copy "_4" .usize)),(237,"_298",.use (.copy "_96" .usize)),
    (237,"_296",.call "bald_input_types::{bald_input_types::InputSymbolId}::from_usize_unchecked"
      [.move "_298" .usize,.move "_297" .usize]),
    (238,"_301",.use (.copy "_100" .other)),(238,"_302",sym "sym_type" "_303"),
    (239,"_304",policy "_306" "_305"),(240,"_307",.binary .eq (.move "_308" .u32) (.int .u32 0)),
    (240,"_311",.other "&(*_93)"),(240,"_315",.other "&_296")]
  rejectChanges data_fn_publish selectedSection [
    (241,"_319",.use (.copy "_118" .other)),(245,"_328",.other "&(*_325)"),
    (247,"_321",.use (.bool false)),(249,"_321",.use (.bool true)),
    (251,"_332",.use (.copy "_96" .usize)),(253,"(*_320)",.use (.int .u32 0))]

end ShardBinding

def main : IO Unit := do
  ShardBinding.checkFlow
  ShardBinding.checkInputs
  IO.println "Checked ELF binding inputs, definition policy and selected section stores."
