import DriverFinishFieldsMoves
import Control_FinishFields

/-! Additional -lean-control -control-data selectors on bald_resolve_run.ullbc,
in a separate namespace. As in driver.manifest the suffix after @ selects source.

    project merge_mid::{impl *}::call_mut @errors.extend(out.errors)
    settle resolve_finish::{impl *}::call_once @settle(arena
    before *::before_numbers @self.first = globals.len()
-/
namespace LinkReference.Equivalence.DriverFinishFields
open Aeneas.Control Data Control_bald_resolve_run Control_FinishFields
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private def moves (xs : List String) := xs.map (fun p => Arg.move p .other)

theorem maps :
    Data.at? data_fn_merge 0 "_5" = some (.use (.move "_1.shard_out" .other)) ∧
    Data.at? data_fn_merge 18 "_35" = some (.use (.move "_5" .other)) ∧
    Data.at? data_fn_merge 18 "_34" = some (.call
      "alloc::vec::{impl core::iter::traits::collect::IntoIterator<T, alloc::vec::into_iter::IntoIter<T, A>> for alloc::vec::Vec<T>}::into_iter"
      (moves ["_35"])) ∧
    Data.at? data_fn_merge 19 "_33" =
      some (.call "core::iter::traits::iterator::Iterator::map" (moves ["_34","_36"])) ∧
    Data.at? data_fn_project 0 "_3" = some (.use (.move "_2.0" .other)) ∧
    Data.at? data_fn_project 0 "_6" = some (.use (.move "_3.errors" .other)) ∧
    Data.at? data_fn_project 1 "_0" = some (.use (.move "_3.map" .other)) ∧
    Data.at? data_fn_merge 20 "_32" =
      some (.call "core::iter::traits::iterator::Iterator::collect" (moves ["_33"])) ∧
    Data.at? data_fn_merge 21 "_39" = some (.use (.move "_32" .other)) ∧
    Data.at? data_fn_merge 21 "_40" = some (.use (.move "_8" .other)) ∧
    Data.at? data_fn_merge 21 "_38" = some (.call
      "bald_resolve_names::{bald_resolve_names::NameIndex<'link>}::new" (moves ["_39","_40"])) ∧
    Data.at? data_fn_merge 22 "_44" = some (.use (.move "_38" .other)) := by decide +kernel

/-- Capture order in the with_arena call and the callee's corresponding
seven arguments. The dictionary for the mutable Rest remains explicit. -/
theorem arena :
    Data.at? data_fn_finish 121 "_281" = some (.construct
      "bald_resolve_run::resolve_finish::{closure#14}<'4174, '4175, '4176, '4177, '4178, '4179, '4180, '4181, '4182, '4183, '4184, '4185, '4186, '4187, '4188, '4189>"
      none (moves ["_282","_283","_284","_285","_286","_287"])) ∧
    Data.at? data_fn_finish 121 "_279" = some (.call
      "bald_input_storage::{bald_input_storage::LinkStorage}::with_arena" (moves ["_280","_281"])) ∧
    (["_5","_7","_6","_9","_8","_11","_10","_12","_14","_13","_16","_15"].map
      (Data.at? data_fn_settle 0)) =
      ["&two-phase-mut (*_3)","&mut (*_1._0)","&two-phase-mut (*_7)","&mut (*_1._1)",
       "&two-phase-mut (*_9)","&mut (*_1._2)","&two-phase-mut (*_11)","&(*_1._3)",
       "&(*_1._4)","&(*_14)","&mut (*_1._5)","&two-phase-mut (*_16)"].map
        (fun p => some (.other p)) ∧
    Data.at? data_fn_settle 0 "_4" = some (.call "bald_resolve_assign::order::settle"
      (moves ["_5","_6","_8","_10","_12","_13","_15"])) := by decide +kernel

theorem handed :
    (["_118","_119","_120","_121","_122","_124","_125"].map (Data.at? data_fn_finish 58)) =
    ["_126.globals","_126.file_globals","_126.shards","_126.errors","_126.positional_history",
     "_126.undefined","_126.tls_candidates"].map (fun p => some (.use (.move p .other))) ∧
    (["_265","_266","_267","_268","_269"].map (Data.at? data_fn_finish 105)) =
      ["_124","_119","_121","_122","_125"].map (fun p => some (.use (.move p .other))) := by
  decide +kernel

/-- GNU takes the false edge and resets first *after* take_bounds.
A range starting at the original merged size needs a separate argument. -/
theorem gnuFirst :
    Data.at? data_fn_before 0 "_6" =
      some (.use (.copy "(*(*_1).inputs.options).symbols.ld_lld" .bool)) ∧
    (fn_before.toList[0]?.join.map Block.exit) =
      some (.switch (.value "move _6") [("true",3),("false",1)] none) ∧
    Data.at? data_fn_before 1 "_8" = some (.other "&(*_4)") ∧
    Data.at? data_fn_before 1 "_7" =
      some (.call "alloc::vec::{alloc::vec::Vec<T>}::len" (moves ["_8"])) ∧
    Data.at? data_fn_before 2 "(*_1).first" = some (.use (.move "_7" .usize)) := by
  exact ⟨by decide +kernel,rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms maps
#print axioms arena
#print axioms handed
#print axioms gnuFirst
end LinkReference.Equivalence.DriverFinishFields
