import GlobalEffects
import Operands

/-! Check the arguments of the resolver and the path from its
winning SymbolRef to placed_section and unwind_section, which
GlobalValues reads in a translation of their own. The promoted constant
for DROPPED comes from a separate ULLBC body. -/
open Aeneas.Control Aeneas.Control.Data Observe Control_bald_layout_assign_values
namespace GlobalEffects.Inputs

def general := resolver ++ "resolve_general::"
def option := "core::option::{core::option::Option<T>}::"
def indexing := "alloc::vec::{impl core::ops::index::Index<I, Clause0_Output> for alloc::vec::Vec<T>}::index"
def sectionRef := "((*_4).2 as variant bald_resolve_types::Definition::Section)._0"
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

def helper (name : String) := "bald_layout_assign_values::" ++ name

def lookup (t : Table) := arguments t && writes t [
  (0,"_6",.other "&(*(*_1).layout).sections.outsecs"), (0,"_7",.other "&(*(*_1).layout).sections.placements"),
  (0,"_8",.other "&(*(*_1).layout).sections.merge"), (0,"_9",.other "&(*(*_1).layout).synthetic.iplt"),
  (1,"_10",.use (.copy sectionRef .other)), (1,"_13",.use (.copy "_10.file" .other)),
  (1,"_12",indexOf "File" "_13"), (2,"_11",.other "&(*(*_1).files)[copy _12]"),
  (2,"_16",.use (.copy "_10.sym" .other)), (2,"_15",indexOf "Symbol" "_16"),
  (3,"_14",.other "&(*(*(*_11)).symbols)[copy _15]"), (3,"_18",.other "&(*_11)"),
  (3,"_19",.use (.copy "_10" .other)), (3,"_22",.other "&(*_7)"),
  (3,"_24",.use (.copy "_10.file" .other)), (3,"_23",indexOf "File" "_24"),
  (4,"_21",.call indexing [.move "_22" .other,.move "_23" .usize]),
  (5,"_20",.other "&(*(*_21)) with_metadata(read (*_21).metadata)"),
  (5,"_17",.call (helper "placed_section") [.move "_18" .other,.move "_19" .other,.move "_20" .other]),
  (7,"_30",.use (.copy "_17" .other)),
  (7,"_29",.call (option ++ "is_some_and") [.move "_30" .other,.move "_31" .other]),
  (10,"_35",.use (.copy "_17" .other)), (10,"_34",.call (helper "unwind_section") [.move "_35" .other]),
  (12,"_36",.use (.copy "(_34 as variant core::option::Option::Some)._0" .other))] &&
  captures t 7 "_31" (general ++ "{closure}<") []

def dropped (t : Table) := writes t [
  (0,"_3",.use (.move "_2.0" .other)), (0,"_4",.use (.copy "_3.1" .other)),
  (0,"_5",.other "&(*_4).out_sec"), (0,"_6",.other "&(*_7)"), (0,"_0",target "_5" "_6")] &&
  promoted t 0 "_7" "{closure}::{promoted_const}"

def constant (name : String) (t : Table) := writes t [
  (0,"_1",.use (.read ("bald_layout_placement::" ++ name) .other)), (0,"_0",.other "&_1")]

def straight (p : Program) (last : Nat) :=
  decide (last < p.size) && (List.range p.size).all fun i =>
    let expected : Option Exit := if i < last then some (.jump (i+1)) else if i == last then some Exit.ret else none
    (p[i]?.join.map Block.exit) == expected

def placement : Bool :=
  lookup data_fn_general && dropped data_fn_dropped && constant "DROPPED" data_fn_discard &&
  straight fn_dropped 1 && straight fn_discard 0

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem projected : placement = true := by decide +kernel

#print axioms projected

end GlobalEffects.Inputs
