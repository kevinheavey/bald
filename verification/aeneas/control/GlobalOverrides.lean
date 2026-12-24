import GlobalSources
import GlobalGraph

/-! The values of linker-defined names and of symbols from shared objects.
A name goes through linker_value, anchor_value and anchor_word. A shared
symbol gets its PLT address, else that of its copy, else zero. -/
open Aeneas.Control Aeneas.Control.Data Observe Control_bald_layout_assign_values
namespace GlobalEffects.Inputs

def isCopy (t : Table) := writes t [
  (0,"_3",.use (.move "_2.0" .other)), (0,"_4",.other "&(*(*_3)).global"), (0,"_5",.other "&(*(*_1)._0)"),
  (0,"_0",.call "bald_input_types::{impl core::cmp::PartialEq<bald_input_types::GlobalId> for bald_input_types::GlobalId}::eq"
    [.move "_4" .other,.move "_5" .other])]

def aliases (t : Table) := writes t [
  (109,"_242",.other "&(*_1)"), (109,"_245",.other "&(*_4)"),
  (109,"_244",.call "bald_resolve_types::{bald_resolve_types::Global<'link>}::name" [.move "_245" .other]),
  (110,"_243",.other "&(*_244) with_metadata(read _244.metadata)"),
  (110,"_241",.call (resolver ++ "linker_value") [.move "_242" .other,.move "_243" .other]),
  (111,"_240",.call branch [.move "_241" .other]),
  (113,"_248",continued "_240"), (113,"_239",.use (.copy "_248" .u64)),
  (114,"_252",.other "&(*_1)"), (114,"_254",.use (.copy "_2" .usize)), (114,"_253",.call globalId [.move "_254" .usize]),
  (115,"_255",.use (.copy "_239" .u64)),
  (115,"_251",.call (resolver ++ "anchor_value") [.move "_252" .other,.move "_253" .other,.move "_255" .u64]),
  (116,"_249",.use (.copy "_251.0" .u64)), (116,"_257",.other "&(*_1)"), (116,"_258",.use (.copy "_249" .u64)),
  (116,"_256",.call (resolver ++ "anchor_word") [.move "_257" .other,.move "_258" .u64]), assignment 117 "_256"]

def imported (t : Table) := writes t [
  (176,"_177",.use (.copy "((*_4).2 as variant bald_resolve_types::Definition::Dynamic).weak" .bool)),
  (184,"_191",.other "&(*_1)"), (184,"_193",.use (.copy "_2" .usize)), (184,"_192",.call globalId [.move "_193" .usize]),
  (185,"_194",.use (.copy "_177" .bool)),
  (185,"_190",.call (resolver ++ "dynamic_value") [.move "_191" .other,.move "_192" .other,.move "_194" .bool]),
  (186,"_188",.use (.copy "_190.0" .other)), (186,"_195",.use (.copy "_188" .other)), assignment 186 "_195"]

/-- Block 32 stores the PLT address, 41 that of a copy, and 48 returns the value. -/
def plt (t : Table) := writes t [
  (0,"_4",.use (.read (symbolValue ++ "ZERO") .other)), (0,"_8",.other "&(*(*_1).layout).dyn_info"),
  (1,"_9",.other "&((*_8) as variant core::option::Option::Some)._0"), (1,"_11",.other "&(*_9)"),
  (1,"_15",.other "&(*(*_1).layout).sections.outsecs"), (1,"_14",.other "&(*_15)"), (1,"_13",.call vec [.move "_14" .other]),
  (2,"_12",.other "&(*_13) with_metadata(read _13.metadata)"), (2,"_16",.use (.copy "_2" .other)),
  (2,"_10",.call "bald_layout_types::{bald_layout_types::DynInfo}::plt_addr"
    [.move "_11" .other,.move "_12" .other,.move "_16" .other]),
  (4,"_17",.use (.copy "(_10 as variant core::option::Option::Some)._0" .u64)),
  (24,"_39",.use (.bool true)), (25,"_39",.use (.bool false)),
  (27,"_40",.use (.copy "_17" .u64)), (27,"_44",.other "&(*_9).metadata.plt_syms"),
  (27,"_43",.call "alloc::vec::{alloc::vec::Vec<T>}::len" [.move "_44" .other]),
  (28,"_42",.cast .u64 (.move "_43" .usize)),
  (28,"_41",.call "bald_elf_ppc64::plt_notoc_shift" [.move "_42" .u64]),
  (29,"_45",.binary (.add .panic) (.copy "_40" .u64) (.copy "_41" .u64)), (29,"_37",.use (.move "_45" .u64)),
  (30,"_37",.use (.copy "_17" .u64)), (31,"_47",.use (.copy "_37" .u64)),
  (31,"_46",resolved "_47"), (32,"_4",.use (.move "_46" .other)), (48,"_61",.use (.copy "_4" .other))] &&
  match at? t 48 "_0" with
  | some (.construct name none [.move "_61" .other,.move "_62" .other]) => starts name "()<"
  | _ => false

def copy (t : Table) := writes t [
  (36,"_53",.other "&(*_9).metadata.copies"), (36,"_52",.call vec [.move "_53" .other]),
  (37,"_51",.other "&(*_52) with_metadata(read _52.metadata)"),
  (37,"_50",.call "core::slice::{[T]}::iter" [.move "_51" .other]),
  (38,"_49",.other "&two-phase-mut _50"), (38,"_55",.other "&_2"),
  (38,"_48",.call "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::find"
    [.move "_49" .other,.move "_54" .other]),
  (40,"_56",.use (.copy "(_48 as variant core::option::Option::Some)._0" .other)),
  (40,"_58",.use (.copy "(*_56).address" .u64)), (40,"_57",resolved "_58"), (41,"_4",.use (.move "_57" .other))] &&
  captures t 38 "_54" (resolver ++ "dynamic_value::{closure}<") [.move "_55" .other]

/-- The only other writes to the value would have a row of their own. -/
def alone (t : Table) := (List.range 49).all fun i => (at? t i "_4").isSome == [0,32,41].contains i

def edges (p : Program) := ([
  (0,present "(*_8)" 1 47), (1,.jump 2), (2,.jump 3), (3,present "_10" 4 36), (4,flag "_19" 5 6), (5,.jump 8),
  (6,.jump 7), (7,.jump 8), (8,flag "_23" 22 9), (9,flag "_24" 35 10), (10,flag "_25" 35 11), (11,.jump 12),
  (12,flag "_26" 13 14), (13,.jump 22), (14,.jump 15), (15,flag "_29" 16 17), (16,.jump 20), (17,.jump 18),
  (18,flag "_32" 19 34), (19,.jump 20), (20,flag "_34" 21 33), (21,.jump 22), (22,flag "_38" 23 30),
  (23,.switch (.variant "(*_9).metadata.arch")
    [("bald_elf_types::Arch::Ppc64",24),("bald_elf_types::Arch::Ppc64Be",24)] (some 25)),
  (24,.jump 26), (25,.jump 26), (26,flag "_39" 27 30), (27,.jump 28), (28,.jump 29), (29,.jump 31), (30,.jump 31),
  (31,.jump 32), (32,.jump 35), (33,.jump 35), (34,.jump 35), (35,.jump 45), (36,.jump 37), (37,.jump 38),
  (38,.jump 39), (39,present "_48" 40 44), (40,.jump 41), (41,flag "_59" 43 42), (42,.jump 43), (43,.jump 45),
  (44,.jump 45), (45,.jump 48), (47,.jump 48), (48,.ret)] : List (Nat × Exit)).all fun (i,e) =>
    p[i]?.join.map Block.exit == some e

def overrides (t : Table) := aliases t && imported t

def shared (t : Table) := plt t && copy t && alone t

def helpers := shared data_fn_dynamic && isCopy data_fn_isCopy && straight fn_isCopy 1

set_option maxHeartbeats 20000000
set_option maxRecDepth 32768

theorem computed : overrides data_fn_general && helpers && edges fn_dynamic := by decide +kernel

#print axioms computed

end GlobalEffects.Inputs
