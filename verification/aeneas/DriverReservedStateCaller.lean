import ControlContract
import Control_bald_elf_finish_resolution

/-! The window in resolution::run after check_script_discarded_references
and before diagnostic policy construction. Generate from the pinned ULLBC
with -lean-control -control-function run=bald_elf_finish_resolution::resolution::run
-control-data run. The two copies at entry identify the request fields.
This local proof does not establish reachability from entry. -/
open Aeneas.Control Aeneas.Control.Data Control_bald_elf_finish_resolution
namespace LinkReference.Equivalence.DriverReservedState
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def pages := chunks% fn_run

def exitAt (pc : Nat) := ((Observe.read pages pc).join).map Block.exit

theorem caller_exit (pc : Nat) :
    exitAt pc = (fn_run[pc]?.join).map Block.exit := by
  unfold exitAt
  rw [Observe.at_block]
  rfl

/-- Check the destinations of direct assignments and calls throughout
the normal graph, so another assignment to the files local between
destructuring and bind cannot silently change the first file. -/
private def fileWrite : Op → Bool
  | .assign "_21" _ | .call "_21" _ => true
  | _ => false

def fileWrites : List Op :=
  pages.flatMap fun page => page.toList.flatMap fun block =>
    match block with
    | none => []
    | some b => b.ops.filter fileWrite

theorem files_from_request : fileWrites = [.assign "_21" "copy _4.files"] := by
  rfl

/-- The request supplies the files and options. The data table keeps the
two reborrows, the full slice metadata and all six operands in order. -/
def CallerArguments : Prop :=
    fileWrites = [.assign "_21" "copy _4.files"] ∧
    (data_fn_run.row? 3).bind (·[0]?) = some ⟨"_9", .use (.copy "_4.resolve" .other)⟩ ∧
    (data_fn_run.row? 3).bind (·[12]?) = some ⟨"_21", .use (.copy "_4.files" .other)⟩ ∧
    data_fn_run.row? 467 = some [
      ⟨"_602", .other "&mut _264"⟩, ⟨"_601", .other "&two-phase-mut (*_602)"⟩,
      ⟨"_603", .other "&(*_21) with_metadata(read _21.metadata)"⟩,
      ⟨"_607", .other "&_30"⟩, ⟨"_606", .other "&(*_607)"⟩,
      ⟨"_605", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref"
        [.move "_606" .other]⟩] ∧
    data_fn_run.row? 468 = some [
      ⟨"_604", .other "&(*_605) with_metadata(read _605.metadata)"⟩,
      ⟨"_608", .use (.copy "_73" .other)⟩, ⟨"_609", .use (.copy "_9.symbols.ld_lld" .bool)⟩,
      ⟨"_610", .use (.copy "_9.relocatable" .bool)⟩,
      ⟨"_600", .call "bald_elf_reserved_symbols::dynamic::bind"
        [.move "_601" .other, .move "_603" .other, .move "_604" .other,
         .move "_608" .other, .move "_609" .bool, .move "_610" .bool]⟩]

theorem caller_arguments : CallerArguments := ⟨files_from_request, rfl, rfl, rfl, rfl⟩

/-- The data table omits drops and assertions. Check the remaining
operations in the normal window against the control graph too. -/
def nonWrites : List Op :=
  [467,468,469,470,471,472].flatMap fun pc =>
    match (Observe.read pages pc).join with
    | none => []
    | some b => b.ops.filter fun
      | .assign .. | .call .. => false
      | _ => true

/-- Every write from the result of bind to the test. The Continue path
consumes the unit payload and borrows the same Resolution at the join. -/
def CallerResult : Prop :=
    nonWrites = [.drop ("conditional_drop[core::ops::control_flow::ControlFlow::" ++
      "{impl core::marker::Destruct for core::ops::control_flow::ControlFlow<B, C>}::" ++
      "drop_glue<'10525, core::result::Result<!, anyhow::Error>, ()>] _599 -> bb472 (unwind: bb840)")] ∧
    data_fn_run.row? 469 = some [
      ⟨"_599", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch"
        [.move "_600" .other]⟩] ∧
    data_fn_run.row? 470 = some [] ∧
    data_fn_run.row? 471 = some [
      ⟨"_613", .use (.copy "(_599 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩] ∧
    data_fn_run.row? 472 = some [⟨"_614", .use (.copy "_9.symbols.ld_lld" .bool)⟩] ∧
    (data_fn_run.row? 477).bind (·[8]?) = some ⟨"_632", .other "&_264"⟩

theorem caller_result : CallerResult := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

open Observe.Contract

/-- Observe all block numbers up to (but excluding) policy construction.
Read every normal edge from the extracted program. -/
def window : Machine Nat := fun pc =>
  if pc = 477 then some ([], .ret)
  else (exitAt pc).map fun e => ([pc], e)

/-- Continue is the Try result of Ok(()). Both LLD reads are of
_9.symbols.ld_lld. No other switch is needed on the GNU path. -/
def answers (lld shared relocatable : Bool) : Answers
  | .variant "_599" => "core::ops::control_flow::ControlFlow::Continue"
  | .value "move _614" => toString lld
  | .value "move _615" => toString shared
  | .value "move _616" => toString relocatable
  | _ => ""

theorem caller_gnu (shared relocatable : Bool) :
    Trace window (answers false shared relocatable) 467 [467,468,469,470,471,472] :=
  traced (fuel := 7) rfl

/-- The same Ok in a non-shared final LLD link reaches the real marker
call. In particular the end of the window does not cut off both arms. -/
theorem caller_lld :
    Trace window (answers true false false) 467
      [467,468,469,470,471,472,473,474,475,476] ∧
    data_fn_run.row? 475 = some [
      ⟨"_619", .other "&mut _264"⟩, ⟨"_618", .other "&two-phase-mut (*_619)"⟩,
      ⟨"_620", .other "&(*_22) with_metadata(read _22.metadata)"⟩,
      ⟨"_617", .call "bald_gc_start_stop::unbind_unprovided_markers"
        [.move "_618" .other, .move "_620" .other]⟩] :=
  ⟨traced (fuel := 11) rfl, rfl⟩

#print axioms files_from_request
#print axioms caller_exit
#print axioms caller_arguments
#print axioms caller_result
#print axioms caller_gnu
#print axioms caller_lld
end LinkReference.Equivalence.DriverReservedState
