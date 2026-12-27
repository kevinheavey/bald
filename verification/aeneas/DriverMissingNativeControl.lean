import Control_bald_elf_finish_resolution

/-! The error branch of resolution::run. Observe writes to the return
place and the three locals carrying the diagnostic result. Keep both
hash-table decisions and all loop edges, including warning emission.
This is a normal control projection, with ordinary moves and drops.
It does not assert termination or interpret the foreign calls. -/
namespace LinkReference.Equivalence.DriverMissingNative
open Aeneas.Control Control_bald_elf_finish_resolution
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

inductive Move where
  | call | take | forward | wrap | unexpected
  deriving DecidableEq

def event : Op → Option Move
  | .call "_666" "bald_undefined_diagnose::diagnose_live_undefined<'10662, '10663, '10664, '10665, '10666>(move _667, move _668, move _669, move _671)" => some .call
  | .assign "_672" "move (_666 as variant core::result::Result::Err)._0" => some .take
  | .assign "_749" "move _672" => some .forward
  | .assign "_0" "core::result::Result::Err { _0: move _749 }" => some .wrap
  | .assign dst _ | .call dst _ =>
    if dst == "_666" || dst == "_672" || dst == "_749" || dst == "_0" then some .unexpected else none
  | _ => none

def errorView : View Move where
  entry := 488
  emit _ b := b.ops.filterMap event
  onEdge pc arm :=
    if pc == 489 && arm != .arm "core::result::Result::Err" then none else some []

def moves : List Move := [.call,.take,.forward,.wrap]

theorem branch :
    fn_run.toList[489]? = some (some ⟨[], .switch (.variant "_666")
      [("core::result::Result::Err",490)] (some 559)⟩) := by
  simp only [fn_run,Array.toList_append,List.append_assoc]
  rfl

theorem errorTrace : traces fn_run errorView 160 = some [moves] := by
  rw [← Array.toArray_toList (xs := fn_run)]
  simp only [fn_run,Array.toList_append,List.append_assoc]
  rfl

theorem errorMoves (w : List Move) : Returns fn_run errorView w ↔ w = moves :=
  (traces_exact errorTrace w).trans List.mem_singleton

#print axioms branch
#print axioms errorMoves
end LinkReference.Equivalence.DriverMissingNative
