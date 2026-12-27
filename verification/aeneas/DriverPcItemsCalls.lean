import DriverPcItemsMachine

/-! Call boundary of the control projection. We only interpret the
short-circuit cases used below. In particular no match predicate, group
access from Option.filter, debug decompressor or script engine runs. -/
open Aeneas.Control Aeneas.Control.Data Control_bald_layout_bin_serial
namespace DriverPcItems.Mir

def defer : Option Bool := do
  guard (at? data_fn_classify 46 "_63" == some (.other "&(*(*_1)._9)"))
  let some (.construct ty none args) := at? data_fn_classify 46 "_62" | none
  guard ("bald_layout_bin_serial::bin_impl::{closure#6}::{closure#2}<".toByteArray.data.toList.isPrefixOf
    ty.toByteArray.data.toList)
  guard (args == [.move "_63" .other, .move "_64" .other])
  let some a ← fn_defer[0]? | none
  guard (a.exit == .switch (.value "move _5") [("true",1),("false",2)] none)
  guard (at? data_fn_defer 0 "_5" == some (.use (.copy "(*(*_1)._0)" .bool)))
  let some b ← fn_defer[2]? | none
  guard (b.exit == .jump 3)
  let some c ← fn_defer[3]? | none
  guard (c.exit == .ret)
  let some (.use (.bool v)) := at? data_fn_defer 2 "_0" | none
  return v

/-- Exact callees on the supported operands. For byte predicates we
restrict the domain to the corresponding short name cases. -/
def invoke (q : Readers) (r : Row) (f : String) (vs : List Val) : Option Val := do
  match f, vs with
  | "core::option::{core::option::Option<T>}::is_some_and", [.mask,.closure] =>
    return .bit r.dropped
  | "bald_section_class::{bald_section_class::SectionClass}::named", [.bit b] =>
    return .bit b
  | "bald_layout_default_names::{bald_layout_default_names::LinkMode}::lld", [.mode] =>
    return .bit false
  | "bald_layout_bin_classify::dropped_final_metadata", [.obj,.num i,.bit false] =>
    guard (i == r.index)
    return .success (.bit (← q.metadata))
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",
      [.success v] => return .cont v
  | "bald_elf_section_contracts::discard_build_id", [.obj,.num i,.bit false] =>
    guard (i == r.index)
    return .bit (← q.buildId)
  | "bald_input_types::{bald_input_types::ObjectFile<'link>}::section_name", [.obj,.header] =>
    return .bytes r.name
  | "bald_layout_bin_names::decompressed_debug_name", [.storage,.obj,.num i,.bytes n] =>
    guard (i == r.index && n == r.name)
    guard (← q.debugName).isNone
    return .noValue
  | "core::option::{core::option::Option<T>}::unwrap_or", [.noValue,v] => return v
  | "bald_layout_bin_names::{bald_layout_bin_names::OrphanNaming}::discarded",
      [.naming,.obj,.bytes n] =>
    guard (n == r.name)
    return .bit (← q.discarded)
  | "bald_layout_bin_names::section_disposition_in", [.header,.bytes n,.debug,.warnings] =>
    guard (n == r.name && (← q.placed))
    return .placed
  | "bald_layout_bin_classify::script_placement", [.claims,.obj,.num i,.bytes n] =>
    guard (i == r.index && n == r.name)
    guard (← q.scriptPlacement).isNone
    return .success .noValue
  | "core::option::{impl core::cmp::PartialEq<core::option::Option<T>> for core::option::Option<T>}::eq",
      [.noValue,.discard] => return .bit false
  | "core::option::{core::option::Option<T>}::is_none", [.noValue]
  | "core::option::{core::option::Option<T>}::is_none", [.noScript] => return .bit true
  | "core::tuple::{impl core::cmp::PartialEq<(U, T)> for (U, T)}::eq", [.emptyPair,.emptyPair] =>
    return .bit true
  | "bald_layout_bin_names::is_gnu_property_section", [.bytes n] =>
    guard (n == r.name)
    return .bit (← q.short).1
  | "bald_layout_bin_names::is_riscv_attributes_section", [.bytes n,.num 62] =>
    guard (n == r.name)
    return .bit (← q.short).2.1
  | "bald_input_types::{bald_input_types::ObjectFile<'link>}::is_eh_frame", [.obj,.bytes n] =>
    return .bit (n == ascii ".eh_frame" || (ascii ".eh_frame.").isPrefixOf n)
  | "bald_layout_bin_names::scripted_orphan_name", [.obj,.bytes n,.header,.naming] =>
    guard (n == r.name)
    return .bytes (← q.orphan)
  | "core::cmp::impls::{impl core::cmp::PartialEq<&'_0 B> for &'_1 A}::eq", [.bytes x,.bytes y] =>
    return .bit (x == y)
  | "bald_layout_default_names::text_group", [.bytes n] =>
    guard (n == r.name)
    return .num (← q.short).2.2.2
  | "core::option::{core::option::Option<T>}::filter", [.noValue,.closure] =>
    return .noValue
  | "bald_layout_bin_classify::uses_default_init_priority", [.noScript,.noValue] =>
    return .bit (← q.defaultPriority)
  | "bald_layout_bin_names::is_init_priority_output", [.bytes n,.bit false] =>
    guard (n == r.name)
    return .bit (← q.short).2.2.1
  | "alloc::vec::{impl core::ops::index::Index<I, Clause0_Output> for alloc::vec::Vec<T>}::index",
      [.groups,.num i] =>
    guard (i == r.index)
    return .bit false
  | "bald_layout_orphan_diagnostics::{bald_layout_orphan_diagnostics::CorePolicy}::unique",
      [.policy] => return .bit false
  | "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref", [.patterns]
  | "core::slice::{[T]}::iter", [.patterns] => return .patterns
  | "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::any",
      [.patterns,.closure] => return .bit false
  | "bald_input_types::{bald_input_types::ObjectFile<'link>}::section_geometry", [.obj,.num i] =>
    guard (i == r.index)
    return .pair r.size r.align
  | "bald_input_types::{bald_input_types::InputSectionId}::from_usize_unchecked", [.num file,.num i] =>
    guard (file < 2^32 && i < 2^32)
    return .ident file i
  | "bald_layout_placement::{bald_layout_placement::Deletions}::total", [.deletions,.ident file i] =>
    guard (file == r.file && i == r.index)
    return .num 0
  | "bald_arithmetic::{bald_arithmetic::Pow2Alignment}::new", [.num a] =>
    guard (a == 1)
    return .pow a
  | _, [.deferred,.num i] =>
    guard (i == r.index && programs[1]?.map Prod.fst == some f
      && ("::call".toByteArray.data.toList.isSuffixOf f.toByteArray.data.toList))
    return .bit (← defer)
  | _, [.sink,.arg p] =>
    guard (("core::ops::function::FnMut<(dyn core::ops::function::FnMut<(bald_layout_bin_serial::Item<".toByteArray.data.toList.isPrefixOf f.toByteArray.data.toList)
      && ("::call_mut".toByteArray.data.toList.isSuffixOf f.toByteArray.data.toList))
    return .sinkCall p
  | _, _ => none

theorem deferred : defer = some false := by decide +kernel
#print axioms deferred
end DriverPcItems.Mir
