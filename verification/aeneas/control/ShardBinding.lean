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
  captured t 237 "_294" "3" [.move "_295" .other,.move "_296" .other] &&
  writes t [
    (233,"_284",.other "&(*_93)"),(233,"_283",sym "is_common" "_284"),
    (235,"_28",.use (.bool true)),(235,"_286",.other "&two-phase-mut (*_100)"),
    (235,"_287",.use (.copy "(*_93).st_size" .u64)),(235,"_288",.use (.copy "(*_93).st_value" .u64)),
    (235,"_290",.other "&(*_93)"),(235,"_289",sym "sym_type" "_290"),
    (236,"_291",.other "&two-phase-mut (*_7) with_metadata(read _7.metadata)"),
    (236,"_293",.use (.copy "_99" .other)),(236,"_292",index "_293"),
    (237,"_295",.other "&mut _29"),(237,"_296",.other "&_99"),
    (237,"_285",.call "bald_resolve_binding::select_common_with_sections" [
      .move "_286" .other,.move "_287" .u64,.move "_288" .u64,.move "_289" .u8,
      .move "_291" .other,.move "_292" .usize,.move "_294" .other])]

private def policy (lld multiple : String) :=
  Rhs.construct "bald_resolve_binding::DefinitionPolicy" none [.move lld .bool,.move multiple .bool]

private def source (t : Table) :=
  captured t 242 "_311" "4" [.move "_312" .other,.move "_313" .other] &&
  captured t 242 "_314" "5" [.move "_315" .other,.move "_316" .other] &&
  writes t [
    (239,"_298",.use (.copy "_46" .usize)),(239,"_299",.use (.copy "_91" .usize)),
    (239,"_297",.call "bald_input_types::{bald_input_types::InputSymbolId}::from_usize_unchecked"
      [.move "_298" .usize,.move "_299" .usize]),
    (240,"_301",.other "&two-phase-mut (*_100)"),(240,"_302",.use (.copy "_297" .other)),
    (240,"_304",.other "&(*_93)"),(240,"_303",sym "binding" "_304"),
    (241,"_306",.use (.copy "(*(*_1)._4)" .bool)),(241,"_307",.use (.copy "(*(*_1)._9)" .bool)),
    (241,"_305",policy "_306" "_307"),(241,"_310",.use (.copy "(*(*_47)).origin" .other)),
    (241,"_309",.call "bald_input_origin::{bald_input_origin::Origin}::extraction_order"
      [.move "_310" .other]),
    (242,"_308",.binary .ne (.move "_309" .u32) (.int .u32 0)),
    (242,"_312",.other "&(*(*_47))"),
    (242,"_313",.other "&(*(*_1)._1) with_metadata(read (*_1)._1.metadata)"),
    (242,"_315",.other "&mut _29"),(242,"_316",.other "&_99"),
    (242,"_300",.call "bald_resolve_binding::select" [
      .move "_301" .other,.move "_302" .other,.move "_303" .u8,.move "_305" .other,
      .move "_308" .bool,.move "_311" .other,.move "_314" .other])]

private def selectedSection (t : Table) :=
  captured t 254 "_334" "6" [] &&
  writes t [
    (243,"_318",.other "&two-phase-mut (*_7) with_metadata(read _7.metadata)"),
    (243,"_320",.use (.copy "_99" .other)),(243,"_319",index "_320"),
    (244,"_317",.call "core::slice::{[T]}::get_mut" [.move "_318" .other,.move "_319" .usize]),
    (246,"_321",.use (.move "(_317 as variant core::option::Option::Some)._0" .other)),
    (247,"_326",.other "&((*_100).3 as variant bald_resolve_types::Definition::Section)._0"),
    (247,"_328",.other "&(*_326)"),(247,"_329",.other "&_297"),
    (247,"_327",.call ("bald_input_types::{impl core::cmp::PartialEq<bald_input_types::" ++
      "InputSymbolId> for bald_input_types::InputSymbolId}::eq") [.move "_328" .other,.move "_329" .other]),
    (249,"_322",.use (.bool true)),(251,"_322",.use (.bool false)),
    (253,"_332",.other "&(*(*_47))"),(253,"_333",.use (.copy "_91" .usize)),
    (253,"_331",.call "bald_input_types::{bald_input_types::ObjectFile<'link>}::sym_real_section"
      [.move "_332" .other,.move "_333" .usize]),
    (254,"_330",.call "core::option::{core::option::Option<T>}::map_or"
      [.move "_331" .other,.int .u32 0,.move "_334" .other]),
    (255,"(*_321)",.use (.move "_330" .u32))]

def checkFlow : IO Unit := do
  for (pc,test) in [(234,Test.value "move _283"),(245,.variant "_317"),
      (246,.variant "(*_100).3"),(248,.value "move _327"),(252,.value "move _322")] do
    let some (some block) := fn_publish[pc]? | throw (IO.userError s!"missing bb{pc}")
    let .switch actual .. := block.exit | throw (IO.userError s!"missing switch at bb{pc}")
    unless actual == test do throw (IO.userError s!"unexpected test at bb{pc}")
  sequences "binding" fn_publish 1 (fun b => [(234,bit (b 0))])
    (fun b => ["common?"] ++ if b 0 then ["type","slot","common"]
      else ["source","binding","order","select"])
    [(233,"::is_common","common?"),(235,"::sym_type","type"),(236,"::index","slot"),
      (237,"::select_common_with_sections","common"),(239,"::from_usize_unchecked","source"),
      (240,"::binding","binding"),(241,"::extraction_order","order"),
      (242,"::select","select")]
    {entry := 233,stop := [243,286]} [234]
  sequences "selected section" fn_publish 3
    (fun b => [(245,arm (b 0) "Some" "*"),(246,arm (b 1) "Section" "*"),
      (248,bit (b 2)),(252,bit (b 1 && b 2))])
    (fun b => ["index","slot"] ++ if !b 0 then [] else
      (if b 1 then ["same?"] else []) ++
      if b 1 && b 2 then ["yes","section","encode","store"] else ["no"])
    [(243,"::index","index"),(244,"::get_mut","slot"),(247,"::eq","same?"),
      (249,"const true","yes"),(251,"const false","no"),(253,"::sym_real_section","section"),
      (254,"::map_or","encode"),(255,"move _330","store")]
    {entry := 243,stop := [258]} [245,246,248,252]

def checkInputs : IO Unit := do
  rejectChanges data_fn_publish common [
    (233,"_283",sym "is_undef" "_284"),(235,"_286",.other "&two-phase-mut (*_6)"),
    (235,"_287",.use (.copy "(*_93).st_value" .u64)),(235,"_288",.use (.copy "(*_93).st_size" .u64)),
    (235,"_289",sym "binding" "_290"),(236,"_293",.use (.copy "_119" .other)),
    (237,"_296",.other "&_119")]
  rejectChanges data_fn_publish source [
    (239,"_298",.use (.copy "_4" .usize)),(239,"_299",.use (.copy "_95" .usize)),
    (239,"_297",.call "bald_input_types::{bald_input_types::InputSymbolId}::from_usize_unchecked"
      [.move "_299" .usize,.move "_298" .usize]),
    (240,"_302",.use (.copy "_99" .other)),(240,"_303",sym "sym_type" "_304"),
    (241,"_305",policy "_307" "_306"),(242,"_308",.binary .eq (.move "_309" .u32) (.int .u32 0)),
    (242,"_312",.other "&(*_93)"),(242,"_316",.other "&_297")]
  rejectChanges data_fn_publish selectedSection [
    (243,"_320",.use (.copy "_119" .other)),(247,"_329",.other "&(*_326)"),
    (249,"_322",.use (.bool false)),(251,"_322",.use (.bool true)),
    (253,"_333",.use (.copy "_95" .usize)),(255,"(*_321)",.use (.int .u32 0))]

end ShardBinding

def main : IO Unit := do
  ShardBinding.checkFlow
  ShardBinding.checkInputs
  IO.println "Checked ELF binding inputs, definition policy and selected section stores."
