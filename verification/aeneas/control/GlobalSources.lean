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
  (12,"_40",.other "&(*(*_1).layout)"), (12,"_42",.use (.copy "_10.file" .other)),
  (12,"_43",.use (.copy "_36" .other)),
  (12,"_41",.call "bald_input_types::{bald_input_types::InputSectionId}::new" [.move "_42" .other,.move "_43" .other]),
  (13,"_44",.use (.copy "(*_14).st_value" .u64)),
  (13,"_39",.call "bald_layout_assign_state::{bald_layout_assign_state::PreparedLayout<'_0>}::eh_frame_label"
    [.move "_40" .other,.move "_41" .other,.move "_44" .u64]),
  (14,"_38",.call "anyhow::context::{impl anyhow::Context<T, !> for core::option::Option<T>}::context"
    [.move "_39" .other,.move "_269" .other]),
  (15,"_37",.call branch [.move "_38" .other]),
  (17,"_47",continued "_37"), (17,"_33",.use (.copy "_47" .u64))]

def ordinary (t : Table) := writes t [
  (31,"_51",.other "&(*(*_11))"), (31,"_52",.use (.copy "_10" .other)), (31,"_53",.use (.copy "_17" .other)),
  (31,"_56",.other "&(*_6)"), (31,"_55",.call vec [.move "_56" .other]),
  (32,"_54",.other "&(*_55) with_metadata(read _55.metadata)"), (32,"_59",.other "&(*_8)"),
  (32,"_58",.call ("bald_layout_placement::merge::{impl core::ops::deref::Deref<" ++
    "[bald_layout_merge_types::FragMap<'link>]> for bald_layout_placement::merge::MergeRows<'link>}::deref")
    [.move "_59" .other]),
  (33,"_57",.other "&(*_58) with_metadata(read _58.metadata)"), (33,"_60",.other "&(*(*_1).deletions)"),
  (33,"_50",.call "bald_layout_assign_symbols::section_sym_value" [.move "_51" .other,.move "_52" .other,
    .move "_53" .other,.move "_54" .other,.move "_57" .other,.move "_60" .other]),
  (34,"_49",.call "anyhow::context::{impl anyhow::Context<T, E> for core::result::Result<T, E>}::with_context"
    [.move "_50" .other,.move "_61" .other]),
  (35,"_48",.call branch [.move "_49" .other]),
  (37,"_66",continued "_48"), (37,"_33",.use (.copy "_66" .u64))]

/-- An IFUNC gets the address of its stub in callable_value. -/
def callable (t : Table) := writes t [
  (39,"_69",.use (.copy "_2" .usize)), (39,"_68",.call globalId [.move "_69" .usize]),
  (40,"_67",.call got [.move "_68" .other]), (42,"_76",.other "&(*_1)"), (42,"_77",.other "&(*_14)"),
  (42,"_78",.use (.copy "_67" .other)), (42,"_79",.use (.copy "_33" .u64)),
  (42,"_75",.call (resolver ++ "callable_value")
    [.move "_76" .other,.move "_77" .other,.move "_78" .other,.move "_79" .u64]), assignment 43 "_75"]

def simple (t : Table) := writes t [
  (80,"_103",.use (.copy "(*_5)" .other)),
  (80,"_102",.call (symbolValue ++ "resolved_value") [.move "_103" .other]),
  (134,"_112",.use (.copy "((*_4).2 as variant bald_resolve_types::Definition::Absolute).value" .u64)),
  (134,"_116",.use (.copy "_112" .u64)), (134,"_115",resolved "_116"), assignment 135 "_115"] &&
  [9,88,149,154,167,172,181,184,193].all fun i =>
    at? t i "(*_5)" == some (.use (.read (symbolValue ++ "ZERO") .other))

def reenter (t : Table) := writes t [
  (162,"_157",.construct "bald_resolve_types::Definition" (some 2) []),
  (162,"(*_4).2",.use (.move "_157" .other)), (162,"_158",.other "&(*_1)"),
  (162,"_159",.use (.copy "_2" .usize)), (162,"_161",.other "&mut (*_4)"),
  (162,"_162",.other "&mut (*_5)"),
  (162,"_0",.call (resolver ++ "resolve_general") [.move "_158" .other,.move "_159" .usize,.move "_160" .other])] &&
  captures t 162 "_160" "()<&" [.move "_161" .other,.move "_162" .other]

def sources (t : Table) := unwind t && ordinary t && callable t && simple t && reenter t

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem supplied : sources data_fn_general = true := by decide +kernel

#print axioms supplied

end GlobalEffects.Inputs
