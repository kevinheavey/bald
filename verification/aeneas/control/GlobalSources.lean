import GlobalOperands

/-! Sources of the seven kinds of writes. Check the pair passed
to the recursive resolver and the prior value read for COMMON. -/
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
  (14,"_45",.other "&(*(*_1).layout)"), (14,"_47",.use (.copy "_11.file" .other)),
  (14,"_48",.use (.copy "_37" .other)),
  (14,"_46",.call "bald_input_types::{bald_input_types::InputSectionId}::new" [.move "_47" .other,.move "_48" .other]),
  (15,"_49",.use (.copy "(*_15).st_value" .u64)),
  (15,"_44",.call "bald_layout_assign_state::{bald_layout_assign_state::PreparedLayout<'_0>}::eh_frame_label"
    [.move "_45" .other,.move "_46" .other,.move "_49" .u64]),
  (16,"_43",.call "anyhow::context::{impl anyhow::Context<T, !> for core::option::Option<T>}::context"
    [.move "_44" .other,.move "_860" .other]),
  (17,"_42",.call branch [.move "_43" .other]),
  (19,"_52",continued "_42"), (19,"_36",.use (.copy "_52" .u64))]

def ordinary (t : Table) := writes t [
  (34,"_56",.other "&(*(*_12))"), (34,"_57",.use (.copy "_11" .other)), (34,"_58",.use (.copy "_18" .other)),
  (34,"_61",.other "&(*_6)"), (34,"_60",.call vec [.move "_61" .other]),
  (35,"_59",.other "&(*_60) with_metadata(read _60.metadata)"), (35,"_64",.other "&(*_8)"),
  (35,"_63",.call ("bald_layout_placement::merge::{impl core::ops::deref::Deref<" ++
    "[bald_layout_merge_types::FragMap<'link>]> for bald_layout_placement::merge::MergeRows<'link>}::deref")
    [.move "_64" .other]),
  (36,"_62",.other "&(*_63) with_metadata(read _63.metadata)"), (36,"_65",.other "&(*(*_1).deletions)"),
  (36,"_55",.call "bald_layout_assign_symbols::section_sym_value" [.move "_56" .other,.move "_57" .other,
    .move "_58" .other,.move "_59" .other,.move "_62" .other,.move "_65" .other]),
  (37,"_54",.call "anyhow::context::{impl anyhow::Context<T, E> for core::result::Result<T, E>}::with_context"
    [.move "_55" .other,.move "_66" .other]),
  (38,"_53",.call branch [.move "_54" .other]),
  (40,"_71",continued "_53"), (40,"_36",.use (.copy "_71" .u64))]

def overrideSection (t : Table) := writes t [
  (42,"_74",.use (.copy "_2" .usize)), (42,"_73",.call globalId [.move "_74" .usize]),
  (43,"_72",.call got [.move "_73" .other]), (45,"_81",.use (.copy "_36" .u64)),
  (45,"_80",resolved "_81"), assignment 46 "_80",
  (46,"_84",.other "&(*_15)"), (46,"_83",.call ty [.move "_84" .other]),
  (47,"_82",.binary .eq (.move "_83" .u8) (.read "bald_elf_types::STT_GNU_IFUNC" .u8)),
  (48,"_86",.other "&(*_9).slots"), (48,"_88",.other "&_72"), (48,"_87",.other "&(*_88)"),
  (48,"_85",.call slots [.move "_86" .other,.move "_87" .other]),
  (50,"_89",.use (.copy "(*(_85 as variant core::option::Option::Some)._0)" .other)),
  (50,"_92",.other "&(*(*_1).prep)"), (50,"_93",.use (.copy "_89" .other)),
  (50,"_94",.use (.copy "(*(*_1).layout).synthetic.iplt_addr" .u64)),
  (50,"_95",.use (.copy "(*(*_1).layout).synthetic.igot_addr" .u64)),
  (50,"_91",.call (preparation ++ "ifunc_address")
    [.move "_92" .other,.move "_93" .other,.move "_94" .u64,.move "_95" .u64]),
  (51,"_90",resolved "_91"), assignment 52 "_90"]

def simple (t : Table) := writes t [
  (186,"_224",.use (.copy "(*_5)" .other)),
  (186,"_223",.call (symbolValue ++ "resolved_value") [.move "_224" .other]),
  (406,"_234",.use (.copy "((*_4).2 as variant bald_resolve_types::Definition::Absolute).value" .u64)),
  (406,"_238",.use (.copy "_234" .u64)), (406,"_237",resolved "_238"), assignment 407 "_237"] &&
  [10,205,216,221,427,432,445,505,525,529,610].all fun i =>
    at? t i "(*_5)" == some (.use (.read (symbolValue ++ "ZERO") .other))

def reenter (t : Table) := writes t [
  (440,"_292",.construct "bald_resolve_types::Definition" (some 2) []),
  (440,"(*_4).2",.use (.move "_292" .other)), (440,"_293",.other "&(*_1)"),
  (440,"_294",.use (.copy "_2" .usize)), (440,"_296",.other "&mut (*_4)"),
  (440,"_297",.other "&mut (*_5)"),
  (440,"_0",.call (resolver ++ "resolve_general") [.move "_293" .other,.move "_294" .usize,.move "_295" .other])] &&
  captures t 440 "_295" "()<&" [.move "_296" .other,.move "_297" .other]

def sources (t : Table) := unwind t && ordinary t && overrideSection t && simple t && reenter t

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem supplied : sources data_fn_general = true := by decide +kernel

#print axioms supplied

end GlobalEffects.Inputs
