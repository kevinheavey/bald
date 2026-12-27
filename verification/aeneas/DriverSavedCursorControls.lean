import DriverSavedCursorTransfer
import DriverSavedCursorHooks
import DriverRefusalWorkControls

/-! Reuse the settled six-row diagnostic control, with one live ID in
the three-row prefix. Overwrite a wrong shell via the actual field moves. -/
open Aeneas Aeneas.Std Result Control_bald_resolve_run
open private build from DriverRefusalWorkControls
private def savedCandidates := build false

namespace LinkReference.Equivalence.DriverSavedCursor.Controls
open DriverRefusalReturns DriverRefusalWork.Controls UndefinedCandidatesCases
open private live from DriverRefusalWorkControls
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

local instance : bald_resolve_assign.Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit
  type5 := Unit

private def row (rank : Std.U8) (strong : Std.U32) : Row Unit :=
  ⟨(),strong,.WeakUndef,rank,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

private def expanded :=
  let d := row 3#u8 0#u32
  alloc.vec.Vec.from [d,row 0#u8 3#u32,d,d,d,d] (by scalar_tac)

private def project (s : Fields) :=
  publish (live 2#u32) (fun g => global g.rank g.strong) expanded s

private def before : Fields := ⟨3,alloc.vec.Vec.from [1#u32] (by scalar_tac)⟩
private def after : Fields := { before with first := 6 }

theorem positive :
    (do
      let s ← exec (steps fn_reset resetView) before expanded.val.length
      exec (steps fn_bind bindView) s expanded.val.length) = ok after ∧
    Work (project after) ∧ indices (project after) = [1] :=
  ⟨resetBind before 6,DriverRefusalWork.Controls.accepted⟩

theorem stale :
    ∃ t, exec (steps fn_bind bindView) before 6 = ok t ∧
      indices (project t) = [1,3,4,5] ∧ indices (project t) ≠ indices (project after) := by
  refine ⟨⟨3,alloc.vec.Vec.from [1#u32,3#u32,4#u32,5#u32] (by scalar_tac)⟩,?_,?_,?_⟩
  · rw [bindSteps]
    simp only [exec,extend]
    rw [dite_eq_left (by decide),dite_eq_left (by change 4 ≤ Usize.max; scalar_tac)]
    rfl
  · rfl
  · change [1,3,4,5] ≠ [1]; decide

theorem wrongPrefix :
    bald_undefined_diagnose.DriverDiagnosticRoom.checkedPrefix
      (project ⟨6,alloc.vec.Vec.from [2#u32] (by scalar_tac)⟩).res = false :=
  DriverRefusalWork.Controls.changed.2

private def gathered : Option (List Nat) :=
  match (do
    let lists ← savedCandidates
    let s ← exec (steps fn_reset resetView) ⟨3,lists.undefined⟩ expanded.val.length
    let t ← exec (steps fn_bind bindView) s expanded.val.length
    ok (indices (project t))).match with
  | .ok ids => some ids
  | _ => none

#guard gathered == some [1]
open bald_undefined_diagnose.DriverResolutionState

private def direct : ProjectedCalls Unit :=
  ⟨fun _ => some,fun _ => some,fun _ _ _ => some,fun _ => some,
   fun _ mask _ => if mask.isNone then some () else none⟩

/-- Exercise the GC-off mask and the optional discard_common call. -/
theorem arrived :
    fromBinder true false ⟨id,id,id⟩ direct { (project after).args with gc_sections := false } (project after).res =
      some (project after).res :=
  (through (j := { project after with args := { (project after).args with gc_sections := false } })
    ⟨positive.2.1.valid,positive.2.1.unique,positive.2.1.ordinary⟩
    true false ⟨id,id,id⟩ direct (project after).res (project after).res
    rfl rfl rfl rfl rfl ⟨rfl,rfl,fun _ g h => ⟨g,h,.inl rfl⟩⟩ (fun _ => rfl)
    rfl ⟨rfl,rfl,fun _ g h => ⟨g,h,.inl rfl⟩⟩ rfl rfl rfl rfl rfl rfl).1

#print axioms arrived
#print axioms positive
#print axioms stale
#print axioms wrongPrefix
end LinkReference.Equivalence.DriverSavedCursor.Controls
