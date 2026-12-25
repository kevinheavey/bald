import Control_bald_elf_replace_dynsym
import DynImportsMir
import Decision

/-! How the rows of the image's table are numbered. What a patch adds, keeps and marks weak is proved about the
translated code in `RequiredVersions` and `WeakVersions`. -/
open Aeneas.Control Aeneas.Control.Data Control_bald_elf_replace_dynsym
open Relr.Dynamic.Incremental Observe

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Imports

structure Constants where
  first : Nat
  mask : Nat
  step : Nat
  deriving Repr, DecidableEq

private def contains := "std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::contains"
private def checked := "core::num::{u16}::checked_add"

/-- Read constants from their typed use sites. Both projections of a raw
index must use the same mask. Reject changes of operation, width or operand. -/
def constants : Option Constants := do
  let some (.construct "bald_elf_replace_dynsym::imports::Requirements" none
      [_, .int .u16 (.ofNat start), _, _]) := at? data_fn_read 1 "_2" | none
  let some (.binary .and (.move "_95" .u16) (.int .u16 (.ofNat mask))) :=
    at? data_fn_read 70 "_94" | none
  guard (at? data_fn_index 0 "_0" == some (.binary .and (.move "_4" .u16) (.int .u16 mask)))
  let some (.call name [.move "_94" .u16, .int .u16 (.ofNat step)]) :=
    at? data_fn_read 70 "_93" | none
  guard (name == checked)
  guard (at? data_fn_read 73 "_89" == some (.call
    "core::cmp::impls::{impl core::cmp::Ord for u16}::max" [.move "_90" .u16, .move "_91" .u16]))
  guard (at? data_fn_read 74 "_2.next" == some (.use (.move "_89" .u16)))
  guard (at? data_fn_bare 0 "_4" == some (.call contains [.move "_5" .other, .move "_6" .other]))
  guard (at? data_fn_bare 1 "_0" == some (.not (.move "_4" .bool)))
  return ⟨start, mask, step⟩

theorem policies :
    ∃ c, constants = some c ∧ c.first = Mir.start ∧
      (∀ n raw, max n ((raw &&& c.mask) + c.step) = Mir.scan n raw) ∧
      (∀ raw, raw &&& c.mask = Mir.reuse raw) ∧
      (∀ had, (!had) = Mir.bare had) := by
  refine ⟨⟨2,32767,1⟩, ?_, rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  decide +kernel

end Imports

def main : IO Unit := do
  require fn_had [(2, "::flat_map"), (3, "::map"), (4, "::filter"), (5, "::collect")]
  IO.println "Checked how the rows of the version table are numbered."
