import ControlChunks
import Control_bald_elf_finish_resolution

/-! caller=bald_elf_finish_resolution::resolution::run with -control-data
from Charon --ullbc --start-from crate::resolution::run.
At resolution.rs:471, _264 is the mutable resolution, _21 the files
and _30 the Vec of discard rows. The borrow ends before block 362. -/
namespace bald_script_gc_roots.DriverAliasState
open Aeneas.Control Aeneas.Control.Data Control_bald_elf_finish_resolution
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

private def pages := chunks% fn_caller

private theorem block (i : Nat) : fn_caller[i]? = Observe.read pages i := by
  rw [Observe.at_block]
  rfl

theorem caller_operands :
    at? data_fn_caller 3 "_9" = some (.use (.copy "_4.resolve" .other)) ∧
    at? data_fn_caller 3 "_21" = some (.use (.copy "_4.files" .other)) ∧
    data_fn_caller.row? 360 = some [
      ⟨"_433", .other "&mut _264"⟩,
      ⟨"_432", .other "&two-phase-mut (*_433)"⟩,
      ⟨"_434", .other "&(*_21) with_metadata(read _21.metadata)"⟩,
      ⟨"_438", .other "&_30"⟩,
      ⟨"_437", .other "&(*_438)"⟩,
      ⟨"_436", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref"
        [.move "_437" .other]⟩] ∧
    (fn_caller[360]?.join.map Block.exit) = some (.jump 361) ∧
    data_fn_caller.row? 361 = some [
      ⟨"_435", .other "&(*_436) with_metadata(read _436.metadata)"⟩,
      ⟨"_439", .use (.copy "_9.symbols.ld_lld" .bool)⟩,
      ⟨"_431", .call "bald_script_gc_roots::discarded_alias_values"
        [.move "_432" .other,.move "_434" .other,.move "_435" .other,.move "_439" .bool]⟩] ∧
    (fn_caller[361]?.join.map Block.exit) = some (.jump 362) := by
  rw [block, block]
  decide

#print axioms caller_operands
end bald_script_gc_roots.DriverAliasState
