import Decision
import Operands
import Control_bald_resolve_shards

/-! Follow a definition after the shard has published its ID and
obtained its mutable global. `resolve_symbol` gets the file, symbol,
mask and global of one record. COMMON supplies size and alignment.
Other definitions use the compact file number and absolute symbol
index. The section cache records a selection only for that source.
SymbolStep proves what this does to a global under GNU rules. This also
covers LLD's rules and the arguments of the call. -/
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
      ty.startsWith ("bald_resolve_shards::resolve_symbol::{closure#" ++ number ++ "}<") && xs == args
  | _ => false

private def called (t : Table) := writes t [
  (125,"_152",.other "&(*(*_1)._1) with_metadata(read (*_1)._1.metadata)"),
  (125,"_153",.use (.copy "(*(*_1)._9)" .other)),(125,"_155",.use (.copy "_43" .usize)),
  (125,"_156",.other "&(*(*_44))"),(125,"_157",.use (.copy "_88" .usize)),
  (125,"_158",.use (.copy "_65" .other)),(125,"_159",.use (.copy "_68" .bool)),
  (125,"_95",.use (.copy "_97.0" .other)),(125,"_96",.use (.move "_97.1" .other)),
  (129,"_163",.other "&two-phase-mut (*_96)"),(129,"_164",.use (.copy "_95" .other)),
  (129,"_165",.other "&two-phase-mut (*_7) with_metadata(read _7.metadata)"),
  (129,"_167",.other "&mut _28"),(129,"_166",.other "&two-phase-mut (*_167)"),
  (129,"_151",.call "bald_resolve_shards::resolve_symbol" [
    .move "_152" .other,.move "_153" .other,.move "_154" .other,.move "_157" .usize,
    .move "_158" .other,.move "_159" .bool,.move "_160" .bool,.move "_163" .other,
    .move "_164" .other,.move "_165" .other,.move "_166" .other])]

private def common (t : Table) :=
  captured t 107 "_155" "2" [] &&
  writes t [
    (103,"_143",.other "&(*_16)"),(103,"_142",sym "is_common" "_143"),
    (105,"(*_11).saw_common",.use (.bool true)),(105,"_147",.other "&two-phase-mut (*_8)"),
    (105,"_148",.use (.copy "(*_16).st_size" .u64)),(105,"_149",.use (.copy "(*_16).st_value" .u64)),
    (105,"_151",.other "&(*_16)"),(105,"_150",sym "sym_type" "_151"),
    (106,"_152",.other "&two-phase-mut (*_10) with_metadata(read _10.metadata)"),
    (106,"_154",.use (.copy "_9" .other)),(106,"_153",index "_154"),
    (107,"_146",.call "bald_resolve_binding::select_common_with_sections" [
      .move "_147" .other,.move "_148" .u64,.move "_149" .u64,.move "_150" .u8,
      .move "_152" .other,.move "_153" .usize,.move "_155" .other])]

/-- What a selection displaces is read before it and recorded after it. -/
private def displaced (t : Table) :=
  let record := fun (pc : Nat) (dst slot loan old id : String) => [
    (pc,loan,Rhs.other "&mut (*_11).positional_history"),(pc,slot,.other ("&two-phase-mut (*" ++ loan ++ ")")),
    (pc,old,.use (.copy "_140" .other)),(pc,id,.use (.copy "_9" .other)),
    (pc,dst,.call "bald_resolve_shards::record_displaced"
      [.move slot .other,.move old .other,.move id .other])]
  writes t ([
    (102,"_141",.other "&(*_8)"),
    (102,"_140",.call "bald_resolve_binding::{bald_resolve_binding::Displaced}::previous" [.move "_141" .other])] ++
    record 110 "_159" "_160" "_161" "_162" "_163" ++ record 126 "_188" "_189" "_190" "_191" "_192")

private def source (t : Table) :=
  captured t 118 "_176" "3" [.move "_177" .other,.move "_178" .other] &&
  captured t 118 "_179" "4" [] &&
  writes t [
    (0,"_12",.use (.copy "_3.0" .usize)),(0,"_13",.use (.copy "_3.1" .other)),
    (0,"_17",.use (.copy "_4" .usize)),(0,"_16",.other "&(*(*_13).symbols)[copy _17]"),
    (115,"_165",.use (.copy "_12" .usize)),(115,"_166",.use (.copy "_4" .usize)),
    (115,"_164",.call "bald_input_types::{bald_input_types::InputSymbolId}::from_usize_unchecked"
      [.move "_165" .usize,.move "_166" .usize]),
    (116,"_168",.other "&two-phase-mut (*_8)"),(116,"_169",.use (.copy "_164" .other)),
    (116,"_171",.other "&(*_16)"),(116,"_170",sym "binding" "_171"),
    (117,"_172",.use (.copy "_2" .other)),(117,"_175",.use (.copy "(*_13).origin" .other)),
    (117,"_174",.call "bald_input_origin::{bald_input_origin::Origin}::extraction_order"
      [.move "_175" .other]),
    (118,"_173",.binary .ne (.move "_174" .u32) (.int .u32 0)),
    (118,"_177",.other "&(*_13)"),(118,"_178",.other "&(*_1) with_metadata(read _1.metadata)"),
    (118,"_167",.call "bald_resolve_binding::select" [
      .move "_168" .other,.move "_169" .other,.move "_170" .u8,.move "_172" .other,
      .move "_173" .bool,.move "_176" .other,.move "_179" .other])]

private def selectedSection (t : Table) :=
  captured t 131 "_202" "5" [] &&
  writes t [
    (120,"_184",.other "&((*_8).2 as variant bald_resolve_types::Definition::Section)._0"),
    (120,"_186",.other "&(*_184)"),(120,"_187",.other "&_164"),
    (120,"_185",.call ("bald_input_types::{impl core::cmp::PartialEq<bald_input_types::" ++
      "InputSymbolId> for bald_input_types::InputSymbolId}::eq") [.move "_186" .other,.move "_187" .other]),
    (122,"_180",.use (.bool true)),(124,"_180",.use (.bool false)),
    (127,"_194",.other "&two-phase-mut (*_10) with_metadata(read _10.metadata)"),
    (127,"_196",.use (.copy "_9" .other)),(127,"_195",index "_196"),
    (128,"_193",.call "core::slice::{[T]}::get_mut" [.move "_194" .other,.move "_195" .usize]),
    (130,"_197",.use (.move "(_193 as variant core::option::Option::Some)._0" .other)),
    (130,"_200",.other "&(*_13)"),(130,"_201",.use (.copy "_4" .usize)),
    (130,"_199",.call "bald_input_types::{bald_input_types::ObjectFile<'link>}::sym_real_section"
      [.move "_200" .other,.move "_201" .usize]),
    (131,"_198",.call "core::option::{core::option::Option<T>}::map_or"
      [.move "_199" .other,.int .u32 0,.move "_202" .other]),
    (132,"(*_197)",.use (.move "_198" .u32)),(134,"_0",.use (.move "_167" .other))]

def checkFlow : IO Unit := do
  for (pc,test) in [(104,Test.value "move _142"),(108,.value "move _156"),(109,.value "move _157"),
      (119,.variant "(*_8).2"),(121,.value "move _185"),(125,.value "move _180"),(129,.variant "_193")] do
    let some (some block) := fn_symbol[pc]? | throw (IO.userError s!"missing bb{pc}")
    let .switch actual .. := block.exit | throw (IO.userError s!"missing switch at bb{pc}")
    unless actual == test do throw (IO.userError s!"unexpected test at bb{pc}")
  sequences "binding" fn_symbol 1 (fun b => [(104,bit (b 0))])
    (fun b => ["previous","common?"] ++ if b 0 then ["type","slot","common"]
      else ["source","binding","order","select"])
    [(102,"::previous","previous"),(103,"::is_common","common?"),(105,"::sym_type","type"),
      (106,"::index","slot"),(107,"::select_common_with_sections","common"),
      (115,"::from_usize_unchecked","source"),(116,"::binding","binding"),
      (117,"::extraction_order","order"),(118,"::select","select")]
    {entry := 102,stop := [108,119]} [104]
  -- Another tentative definition displaces nothing.
  sequences "displaced by common" fn_symbol 2 (fun b => [(108,bit (b 0)),(109,bit (b 1))])
    (fun b => if !b 0 && b 1 then ["record"] else [])
    [(110,"::record_displaced","record")] {entry := 108,stop := [135]} [108,109]
  sequences "selected section" fn_symbol 3
    (fun b => [(119,arm (b 0) "Section" "*"),(121,bit (b 1)),(125,bit (b 0 && b 1)),
      (129,arm (b 2) "Some" "*")])
    (fun b => (if b 0 then ["same?"] else []) ++
      if b 0 && b 1 then ["yes","record","index","slot"] ++ (if b 2 then ["section","encode","store"] else [])
      else ["no"])
    [(120,"::eq","same?"),(122,"const true","yes"),(124,"const false","no"),
      (126,"::record_displaced","record"),(127,"::index","index"),(128,"::get_mut","slot"),
      (130,"::sym_real_section","section"),(131,"::map_or","encode"),(132,"move _198","store")]
    {entry := 119,stop := [135]} [119,121,125,129]

def checkInputs : IO Unit := do
  rejectChanges data_fn_publish called [
    (125,"_155",.use (.copy "_4" .usize)),(125,"_156",.other "&(*(*_1)._1)"),
    (125,"_157",.use (.copy "_43" .usize)),(125,"_159",.use (.bool false)),
    (129,"_163",.other "&two-phase-mut (*_6)"),(129,"_164",.use (.copy "_113" .other))]
  rejectChanges data_fn_symbol common [
    (103,"_142",sym "is_undef" "_143"),(105,"_147",.other "&two-phase-mut (*_10)"),
    (105,"_148",.use (.copy "(*_16).st_value" .u64)),(105,"_149",.use (.copy "(*_16).st_size" .u64)),
    (105,"_150",sym "binding" "_151"),(106,"_154",.use (.copy "_4" .other))]
  rejectChanges data_fn_symbol displaced [
    (102,"_141",.other "&(*_10)"),(110,"_162",.use (.copy "_141" .other)),
    (126,"_191",.use (.copy "_141" .other)),(126,"_192",.use (.copy "_164" .other))]
  rejectChanges data_fn_symbol source [
    (115,"_165",.use (.copy "_4" .usize)),(115,"_166",.use (.copy "_12" .usize)),
    (115,"_164",.call "bald_input_types::{bald_input_types::InputSymbolId}::from_usize_unchecked"
      [.move "_166" .usize,.move "_165" .usize]),
    (116,"_169",.use (.copy "_9" .other)),(116,"_170",sym "sym_type" "_171"),
    (118,"_173",.binary .eq (.move "_174" .u32) (.int .u32 0)),
    (118,"_177",.other "&(*_16)")]
  rejectChanges data_fn_symbol selectedSection [
    (120,"_187",.other "&(*_184)"),(122,"_180",.use (.bool false)),(124,"_180",.use (.bool true)),
    (127,"_196",.use (.copy "_164" .other)),(130,"_201",.use (.copy "_12" .usize)),
    (132,"(*_197)",.use (.int .u32 0))]

end ShardBinding

def main : IO Unit := do
  ShardBinding.checkFlow
  ShardBinding.checkInputs
  IO.println "Checked ELF binding inputs, displaced definitions and selected section stores."
