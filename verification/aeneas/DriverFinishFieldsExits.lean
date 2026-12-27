import DriverFinishFieldsReturn
import Control_bald_resolve_symver

/-! Discriminants before the constructor. These are normal MIR edges,
not proof that a particular reserved-symbol check accepts. In the
ordinary error path there is no --noinhibit-exec filter. Sorting can
change the error order but cannot change emptiness. -/
namespace LinkReference.Equivalence.DriverFinishFields
open Aeneas.Control Data Control_bald_resolve_run
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
open Control_bald_resolve_symver

/-- dynamic_defaults::*::apply @self.0.is_empty(). Only the empty
Pending path returns before decomposing the BoundInputs loans. -/
def pending (empty : Bool) : View Nat where
  emit pc _ := [pc]
  onEdge pc choice :=
    if pc == 1 then
      if choice = .arm (if empty then "true" else "false") then some [] else none
    else some []

theorem noDefaults (w : List Nat) :
    Returns fn_pending (pending true) w ↔ w = [0,1,2,14,21] := by
  rw [← List.mem_singleton]
  apply traces_exact (budget := 8)
  rfl

theorem noOrphans :
    Data.at? data_fn_finish 123 "_307" =
      some (.other "&(*_4.orphans) with_metadata(read _4.orphans.metadata)") ∧
    Data.at? data_fn_finish 123 "_306" =
      some (.call "core::slice::{[T]}::is_empty" [.move "_307" .other]) ∧
    (fn_finish.toList[124]?.join.map Block.exit) =
      some (.switch (.value "move _306") [("true",125),("false",126)] none) ∧
    (fn_finish.toList[125]?.join.map Block.exit) = some (.jump 130) ∧
    Data.at? data_fn_finish 130 "_327" = some (.use (.move "_294" .other)) ∧
    Data.at? data_fn_finish 132 "_326" = some (.call
      "bald_resolve_symver::dynamic_defaults::{bald_resolve_symver::dynamic_defaults::Pending}::apply"
      [.move "_327" .other,.move "_328" .other,.move "_329" .other]) ∧
    Data.at? data_fn_pending 0 "_5" = some (.other "&_1._0") ∧
    Data.at? data_fn_pending 0 "_4" = some (.call "alloc::vec::{alloc::vec::Vec<T>}::is_empty"
      [.move "_5" .other]) ∧
    (fn_pending.toList[1]?.join.map Block.exit) =
      some (.switch (.value "move _4") [("true",2),("false",3)] none) ∧
    (fn_pending.toList[2]?.join.map Block.exit) = some (.jump 14) := by
  refine ⟨?_,?_,rfl,rfl,?_,?_,?_,?_,rfl,rfl⟩ <;> decide +kernel

#print axioms noDefaults
#print axioms noOrphans


def bases : View Nat where
  entry := 4
  stop pc := pc == 7 || pc == 473
  emit pc _ := [pc]

theorem reserved (w : List Nat) :
    Returns fn_finish bases w ↔ w ∈ [[4,5,6,473],[4,5,6,7]] := by
  apply traces_exact (budget := 10)
  rfl

def errors (clear : Bool) : View Nat where
  entry := 141
  stop pc := pc == 152 || pc == 353
  emit pc _ := [pc]
  onEdge pc choice :=
    if pc == 142 || pc == 150 then
      if choice = .arm (if clear then "true" else "false") then some [] else none
    else if pc == 146 then
      if choice = .arm "false" then some [] else none
    else some []

theorem checkedErrors (clear : Bool) (w : List Nat) :
    Returns fn_finish (errors clear) w ↔
      w = if clear then [141,142,143,152] else [141,142,144,145,146,149,150,351,352,353] := by
  rw [← List.mem_singleton]
  apply traces_exact (budget := 14)
  cases clear <;> rfl

theorem discriminants :
    Data.at? data_fn_finish 4 "_35" =
      some (.call "bald_elf_reserved_symbols::check_table_bases"
        [.move "_36" .other,.move "_38" .other,.move "_39" .bool,.move "_40" .bool]) ∧
    (fn_finish.toList[6]?.join.map Block.exit) = some (.switch (.variant "_34")
      [("core::ops::control_flow::ControlFlow::Continue",7),
       ("core::ops::control_flow::ControlFlow::Break",473)] none) ∧
    Data.at? data_fn_finish 141 "_383" = some (.other "&_290") ∧
    Data.at? data_fn_finish 141 "_382" = some (.call "alloc::vec::{alloc::vec::Vec<T>}::is_empty"
      [.move "_383" .other]) ∧
    Data.at? data_fn_finish 149 "_395" = some (.other "&_290") ∧
    Data.at? data_fn_finish 149 "_394" = some (.call "alloc::vec::{alloc::vec::Vec<T>}::is_empty"
      [.move "_395" .other]) ∧
    Data.at? data_fn_finish 351 "_399" = some (.use (.move "_290" .other)) ∧
    Data.at? data_fn_finish 352 "_396" =
      some (.call "bald_error::resolution" [.move "_397" .other]) := by
  refine ⟨?_,rfl,?_⟩ <;> decide +kernel

open Aeneas Aeneas.Std Result bald_undefined_diagnose DriverDiagnosedBinder
variable {δ β : Type} [Foreign δ] [bald_resolve_shard_state.Foreign β]

/-- Neither error is an Entry.fields failure. Both feed Err to the same
binder continuation. A failed gather, in contrast, cannot supply a job. -/
theorem bypass (e : Entry δ β) (err : anyhow.Error) (q : DriverDiagnoseJoin.Path δ)
    (j : DriverProductionRefusal.Job δ) :
    resume e q j (ok (.Err err)) = ok (some (.Err err)) := by
  unfold resume
  exact (propagate err _ _).1

theorem gatherFailure (e : Entry δ β) {err}
    (bad : bald_resolve_shard_state.ShardLists.gather e.mid.deref = fail err) :
    e.resolve = fail err ∧ e.read = none := by
  have run : e.resolve = fail err := by
    simp only [Entry.resolve,DriverBinderResult.finish,bad,bind_fail]
  exact ⟨run,by rw [Entry.read,run]; rfl⟩

#print axioms reserved
#print axioms checkedErrors
#print axioms discriminants
#print axioms bypass
#print axioms gatherFailure
end LinkReference.Equivalence.DriverFinishFields
