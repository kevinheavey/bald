import GlobalOperands

/-! Sources of each kind of write. Check the pair passed to the
recursive resolver and the prior value read for COMMON. -/
open Aeneas.Control.Data Observe Control_bald_layout_assign_values
namespace GlobalEffects.Inputs

def vec := "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref"
def slots := "std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::get"
def got := "bald_got_key::{bald_got_key::GotTarget}::global"
def globalId := "bald_input_types::{bald_input_types::GlobalId}::from_usize_unchecked"

def resolved (arg : String) := Rhs.call (symbolValue ++ "resolved") [.move arg .u64]

def assignment (pc : Nat) (v : String) : Observe.Definition :=
  (pc,"(*_5)",.use (.move v .other))

def continued (v : String) :=
  Rhs.use (.copy ("(" ++ v ++ " as variant core::ops::control_flow::ControlFlow::Continue)._0") .u64)

def unwind (t : Table) := writes t [
  (12,"_41",.other "&(*(*_1).layout)"), (12,"_43",.use (.copy "_10.file" .other)),
  (12,"_44",.use (.copy "_37" .other)),
  (12,"_42",.call "bald_input_types::{bald_input_types::InputSectionId}::new" [.move "_43" .other,.move "_44" .other]),
  (13,"_45",.use (.copy "(*_14).st_value" .u64)),
  (13,"_40",.call "bald_layout_assign_state::{bald_layout_assign_state::PreparedLayout<'_0>}::eh_frame_label"
    [.move "_41" .other,.move "_42" .other,.move "_45" .u64]),
  (14,"_39",.call "anyhow::context::{impl anyhow::Context<T, !> for core::option::Option<T>}::context"
    [.move "_40" .other,.move "_270" .other]),
  (15,"_38",.call branch [.move "_39" .other]),
  (17,"_48",continued "_38"), (17,"_34",.use (.copy "_48" .u64))]

def ordinary (t : Table) := writes t [
  (31,"_52",.other "&(*(*_11))"), (31,"_53",.use (.copy "_10" .other)), (31,"_54",.use (.copy "_17" .other)),
  (31,"_57",.other "&(*_6)"), (31,"_56",.call vec [.move "_57" .other]),
  (32,"_55",.other "&(*_56) with_metadata(read _56.metadata)"), (32,"_60",.other "&(*_8)"),
  (32,"_59",.call ("bald_layout_placement::merge::{impl core::ops::deref::Deref<" ++
    "[bald_layout_merge_types::FragMap<'link>]> for bald_layout_placement::merge::MergeRows<'link>}::deref")
    [.move "_60" .other]),
  (33,"_58",.other "&(*_59) with_metadata(read _59.metadata)"), (33,"_61",.other "&(*(*_1).deletions)"),
  (33,"_51",.call "bald_layout_assign_symbols::section_sym_value" [.move "_52" .other,.move "_53" .other,
    .move "_54" .other,.move "_55" .other,.move "_58" .other,.move "_61" .other]),
  (34,"_50",.call "anyhow::context::{impl anyhow::Context<T, E> for core::result::Result<T, E>}::with_context"
    [.move "_51" .other,.move "_62" .other]),
  (35,"_49",.call branch [.move "_50" .other]),
  (37,"_67",continued "_49"), (37,"_34",.use (.copy "_67" .u64))]

/-- An IFUNC gets the address of its stub in callable_value. -/
def callable (t : Table) := writes t [
  (39,"_70",.use (.copy "_2" .usize)), (39,"_69",.call globalId [.move "_70" .usize]),
  (40,"_68",.call got [.move "_69" .other]), (42,"_77",.other "&(*_1)"), (42,"_78",.other "&(*_14)"),
  (42,"_79",.use (.copy "_68" .other)), (42,"_80",.use (.copy "_34" .u64)),
  (42,"_76",.call (resolver ++ "callable_value")
    [.move "_77" .other,.move "_78" .other,.move "_79" .other,.move "_80" .u64]), assignment 43 "_76"]

def simple (t : Table) := writes t [
  (80,"_104",.use (.copy "(*_5)" .other)),
  (80,"_103",.call (symbolValue ++ "resolved_value") [.move "_104" .other]),
  (134,"_113",.use (.copy "((*_4).2 as variant bald_resolve_types::Definition::Absolute).value" .u64)),
  (134,"_117",.use (.copy "_113" .u64)), (134,"_116",resolved "_117"), assignment 135 "_116"] &&
  [9,88,149,154,167,172,181,184,193].all fun i =>
    at? t i "(*_5)" == some (.use (.read (symbolValue ++ "ZERO") .other))

def reenter (t : Table) := writes t [
  (162,"_158",.construct "bald_resolve_types::Definition" (some 2) []),
  (162,"(*_4).2",.use (.move "_158" .other)), (162,"_159",.other "&(*_1)"),
  (162,"_160",.use (.copy "_2" .usize)), (162,"_162",.other "&mut (*_4)"),
  (162,"_163",.other "&mut (*_5)"),
  (162,"_0",.call (resolver ++ "resolve_general") [.move "_159" .other,.move "_160" .usize,.move "_161" .other])] &&
  captures t 162 "_161" "()<&" [.move "_162" .other,.move "_163" .other]

def sources (t : Table) := unwind t && ordinary t && callable t && simple t && reenter t

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem supplied : sources data_fn_general = true := by decide +kernel

#print axioms supplied

end GlobalEffects.Inputs
