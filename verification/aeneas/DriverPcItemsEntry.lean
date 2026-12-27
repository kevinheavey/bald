import DriverPcItemsTrace
import DriverPcItemsDisposition
import Control_bald_layout_default_names

/-! Live-ins of the row slice in bin_impl. Check that the same file
argument selects the object and COMDAT mask. Name flags come from that
object. The claim slot uses the captured script, group flags start clear
and the GNU final mode bypasses the group-member writes. This stops
before construction of the iterators. -/
open Aeneas.Control Aeneas.Control.Data Control_bald_layout_bin_serial
open Control_bald_layout_default_names
namespace DriverPcItems.Entry
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def start (b : GuardBody) : Option Nat :=
  b.pick 0 [] (.variant "_1") "bald_layout_default_names::LinkMode::Gnu"

private def mode (b : GuardBody) : Option Bool := do b.boolRet (← start b)

def merge : Option Bool := do
  let b : GuardBody := ⟨fn_merges,data_fn_merges⟩
  let pc ← start b
  let some [⟨"_2", .use (.bool v)⟩] := b.data.row? pc | none
  let j ← b.jump pc [⟨"_2", .use (.bool v)⟩]
  let .ret ← b.checked j [⟨"_0", .not (.move "_2" .bool)⟩] | none
  return !v

theorem gnu :
    mode ⟨fn_lld,data_fn_lld⟩ = some false ∧
    mode ⟨fn_relocatable,data_fn_relocatable⟩ = some false ∧
    mode ⟨fn_preserves,data_fn_preserves⟩ = some false ∧ merge = some true := by
  decide +kernel

private def jump (pc : Nat) (row : List Write) : Option Nat := do
  let some b ← Mir.graph pc | none
  guard (data_fn_classify.row? pc == some row)
  let .jump dst := b.exit | none
  return dst

def beforeRows : Option Nat := do
  let a ← jump 0 [
    ⟨"_3", .use (.move "_2.0" .usize)⟩, ⟨"_4", .use (.move "_2.1" .other)⟩,
    ⟨"_6", .use (.copy "_3" .usize)⟩, ⟨"_5", .use (.copy "(*(*_1)._0)[copy _6]" .other)⟩,
    ⟨"_8", .use (.copy "(*(*_1)._1)" .other)⟩, ⟨"_9", .other "&(*_5)"⟩,
    ⟨"_7", .call "bald_layout_input_placement::claims" [.move "_8" .other,.move "_9" .other]⟩]
  let b ← jump a [
    ⟨"_12", .use (.copy "(*_5).name_flags" .other)⟩,
    ⟨"_11", .call "bald_section_class::features::{bald_section_class::features::NameFlags}::gnu_warnings"
      [.move "_12" .other]⟩]
  let c ← jump b [
    ⟨"_14", .use (.copy "(*(*_1)._2)" .other)⟩,
    ⟨"_13", .call "bald_layout_default_names::{bald_layout_default_names::LinkMode}::lld" [.move "_14" .other]⟩]
  let d ← jump c [
    ⟨"_10", .call "bald_input_policy::warnings::{bald_input_policy::warnings::Sections}::for_input"
      [.move "_11" .bool,.move "_13" .bool]⟩]
  let e ← jump d [
    ⟨"_17", .use (.copy "_3" .usize)⟩, ⟨"_16", .other "&(*(*_1)._7)[copy _17]"⟩,
    ⟨"_15", .call "core::option::{core::option::Option<T>}::as_deref" [.move "_16" .other]⟩]
  let f ← jump e [
    ⟨"_20", .other "&(*(*_5).sections) with_metadata(read (*_5).sections.metadata)"⟩,
    ⟨"_19", .call "core::slice::{[T]}::len" [.move "_20" .other]⟩]
  let g ← jump f [
    ⟨"_18", .call "alloc::vec::from_elem_global" [.bool false,.move "_19" .usize]⟩]
  let h ← jump g [
    ⟨"_22", .use (.copy "(*(*_1)._2)" .other)⟩,
    ⟨"_21", .call "bald_layout_default_names::{bald_layout_default_names::LinkMode}::preserves_groups"
      [.move "_22" .other]⟩]
  let some br ← Mir.graph h | none
  guard (data_fn_classify.row? h == some [])
  let .switch (.value "move _21") cases _ := br.exit | none
  let chosen ← mode ⟨fn_preserves,data_fn_preserves⟩
  jump (← cases.lookup (toString chosen)) []

theorem captures : beforeRows = some 46 := by decide +kernel

#print axioms captures
#print axioms gnu
end DriverPcItems.Entry
