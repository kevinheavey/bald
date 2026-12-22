import GlobalEffects
import Operands

/-! Check the arguments of the resolver and the path from its
winning SymbolRef to a section placement. The promoted constants
for the two comparisons come from separate ULLBC bodies. -/
open Aeneas.Control Aeneas.Control.Data Observe Control_bald_layout_assign_values
namespace GlobalEffects.Inputs

def general := resolver ++ "resolve_general::"
def option := "core::option::{core::option::Option<T>}::"
def indexing := "alloc::vec::{impl core::ops::index::Index<I, Clause0_Output> for alloc::vec::Vec<T>}::index"
def sectionRef := "((*_4).3 as variant bald_resolve_types::Definition::Section)._0"
def ty := "bald_elf_abi::{bald_elf_abi::Sym}::sym_type"
def branch := "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch"

def indexOf (kind arg : String) :=
  Rhs.call ("bald_input_types::{bald_input_types::" ++ kind ++ "Id}::index") [.move arg .other]

/-- Keep the path through the opening angle bracket. Lifetimes
following that delimiter are compiler-generated. -/
def starts (name head : String) := String.Pos.Raw.extract name 0 ⟨head.utf8ByteSize⟩ == head

def captures (t : Table) (pc : Nat) (v head : String) (args : List Arg) :=
  match at? t pc v with
  | some (.construct name none fields) => starts name head && fields == args
  | _ => false

def promoted (t : Table) (pc : Nat) (v head : String) :=
  match at? t pc v with
  | some (.use (.read name .other)) => starts name (general ++ head ++ "<")
  | _ => false

def target (x y : String) :=
  Rhs.call ("bald_layout_placement::{impl core::cmp::PartialEq<bald_layout_placement::PlacementTarget>" ++
    " for bald_layout_placement::PlacementTarget}::eq") [.move x .other,.move y .other]

def arguments (t : Table) := writes t [
  (0,"_4",.use (.move "_3.0" .other)), (0,"_5",.use (.move "_3.1" .other))]

def lookup (t : Table) := arguments t && writes t [
  (0,"_6",.other "&(*(*_1).layout).sections.outsecs"), (0,"_7",.other "&(*(*_1).layout).sections.placements"),
  (0,"_8",.other "&(*(*_1).layout).sections.merge"), (0,"_9",.other "&(*(*_1).layout).synthetic.iplt"),
  (1,"_11",.use (.copy sectionRef .other)), (1,"_14",.use (.copy "_11.file" .other)),
  (1,"_13",indexOf "File" "_14"), (2,"_12",.other "&(*(*_1).files)[copy _13]"),
  (2,"_17",.use (.copy "_11.sym" .other)), (2,"_16",indexOf "Symbol" "_17"),
  (3,"_15",.other "&(*(*(*_12)).symbols)[copy _16]"), (3,"_20",.other "&(*(*_12))"),
  (3,"_22",.use (.copy "_11.sym" .other)), (3,"_21",indexOf "Symbol" "_22"),
  (4,"_19",.call "bald_input_types::{bald_input_types::ObjectFile<'link>}::sym_real_section"
    [.move "_20" .other,.move "_21" .usize]),
  (5,"_24",.other "&(*_7)"), (5,"_25",.other "&_11.file"),
  (5,"_18",.call (option ++ "and_then") [.move "_19" .other,.move "_23" .other]),
  (8,"_33",.use (.copy "_18" .other)),
  (8,"_32",.call (option ++ "is_some_and") [.move "_33" .other,.move "_34" .other]),
  (12,"_37",.use (.copy "(_18 as variant core::option::Option::Some)._0.0" .other)),
  (12,"_38",.use (.copy "(_18 as variant core::option::Option::Some)._0.1" .other)),
  (12,"_40",.other "&(*_38).out_sec"), (12,"_41",.other "&(*_855)"), (12,"_39",target "_40" "_41")] &&
  captures t 5 "_23" (general ++ "{closure}<") [.move "_24" .other,.move "_25" .other] &&
  captures t 8 "_34" (general ++ "{closure#2}<") [] &&
  promoted t 12 "_855" "{promoted_const#23}"

def placed (t : Table) := writes t [
  (0,"_3",.use (.move "_2.0" .other)), (0,"_7",.other "&(*_1._0)"),
  (0,"_9",.use (.copy "(*_1._1)" .other)), (0,"_8",indexOf "File" "_9"),
  (1,"_6",.call indexing [.move "_7" .other,.move "_8" .usize]),
  (2,"_5",.other "&(*(*_6)) with_metadata(read (*_6).metadata)"),
  (2,"_11",.use (.copy "_3" .other)), (2,"_10",indexOf "Section" "_11"),
  (3,"_4",.call "core::slice::{[T]}::get" [.move "_5" .other,.move "_10" .usize]),
  (4,"_13",.other "&_3"), (4,"_0",.call (option ++ "map") [.move "_4" .other,.move "_12" .other])] &&
  captures t 4 "_12" (general ++ "{closure}::{closure}<") [.move "_13" .other]

def pair (t : Table) := writes t [
  (0,"_3",.use (.move "_2.0" .other)), (0,"_4",.use (.copy "(*_1._0)" .other)),
  (0,"_5",.use (.copy "_3" .other))] &&
  captures t 0 "_0" "()<bald_input_types::SectionId, &" [.move "_4" .other,.move "_5" .other]

def dropped (t : Table) := writes t [
  (0,"_3",.use (.move "_2.0" .other)), (0,"_4",.use (.copy "_3.1" .other)),
  (0,"_5",.other "&(*_4).out_sec"), (0,"_6",.other "&(*_7)"), (0,"_0",target "_5" "_6")] &&
  promoted t 0 "_7" "{closure#2}::{promoted_const}"

def constant (name : String) (t : Table) := writes t [
  (0,"_1",.use (.read ("bald_layout_placement::" ++ name) .other)), (0,"_0",.other "&_1")]

def straight (p : Program) (last : Nat) :=
  decide (last < p.size) && (List.range p.size).all fun i =>
    let expected : Option Exit := if i < last then some (.jump (i+1)) else if i == last then some Exit.ret else none
    (p[i]?.join.map Block.exit) == expected

def placement : Bool :=
  lookup data_fn_general && placed data_fn_placed && pair data_fn_pair && dropped data_fn_dropped &&
  constant "EH_FRAME_SEC" data_fn_eh && constant "DROPPED" data_fn_discard &&
  straight fn_placed 5 && straight fn_pair 0 && straight fn_dropped 1 &&
  straight fn_eh 0 && straight fn_discard 0

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem projected : placement = true := by decide +kernel

#print axioms projected

end GlobalEffects.Inputs
