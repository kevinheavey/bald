import DriverWriterApartStripped
import DriverStoreBoundsControls

namespace LinkReference.Equivalence.DriverWriterApart.Controls
open LinkRoutes DriverProductionObserve DriverEmptyDynamic DriverWriters
open DriverTablesReturn DriverExtent.Examples DriverAppliedJobs

/-- Includes a PC32 overwrite, unloaded bytes and the aligned split. -/
theorem placed : LinkRoutes.Apart (queue DriverStoreBounds.Controls.jobs) :=
  ofBounds DriverStoreBounds.Controls.evidence (Bool.and_eq_true_iff.mpr
    ⟨SystemLink.Stages.LayoutImage.pairs_apart (by decide),
     SystemLink.Stages.LayoutImage.pairs_apart (by decide)⟩) rfl rfl

private def job : BufferChain.Job Nat :=
  ⟨3,fun b => (.ok (),b),fun b => (.ok (),b),fun b => (.ok (),b),
    fun b => (.ok (),b),none⟩
private def dir : DriverTablesReturn.Directory := ⟨3,⟨#[65]⟩,5,⟨#[6]⟩⟩
private def share : DriverStoreBounds.Share := ⟨1,⟨#[1,2]⟩,[(1,⟨#[3]⟩)]⟩
private def note : Pieces := [(2,⟨#[4]⟩)]
private def one : Content := ⟨share.trace,stores note⟩
private def writer : Calls types.types := {calls (some 6) with
  contents := fun _ _ _ _ _ => some one
  tables := fun _ _ _ _ _ => trace (E := Nat) (.ok dir)
  headers := fun _ _ _ _ _ => some [(0,9)]}
private def jobs : Writers writer () [] () () () :=
  ⟨6,one,[],[],stores dir.pieces,[(0,9)],rfl,rfl,rfl,rfl,rfl,rfl⟩

private def witness : Stripped jobs job (.ok dir) := by
  refine ⟨1,[9,8],[share],note,by decide,?_,?_,?_,?_,rfl,rfl,rfl⟩
  · intro q m
    obtain rfl := List.mem_singleton.mp m
    decide
  · intro j m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨⟨#[1,3]⟩,rfl⟩
  · intro q m
    obtain rfl := List.mem_singleton.mp m
    decide
  · intro d ok
    cases ok
    decide

/-- The note, edit and copy can all touch byte 2 in job zero. -/
theorem overwritten : LinkRoutes.Apart (queue jobs) := witness.queueApart rfl rfl

private def ticks := [3,0,4,3,0,0,3,0,0,1,2,3,4].map some
#guard (applyJobs (queue jobs) (zeros 6) ticks).map (·.2.data) == some #[9,1,4,65,0,6]

/-- Duplicating the zero padding store in the content job is invisible
even on a completed run, but violates conflict freedom. -/
private def collision : List Stores := [[(4,0)],[],[],stores dir.pieces,[]]
#guard (applyJobs collision (zeros 6) ([3,0,3,3,0,1,2,3,4].map some)).map (·.2.data) ==
  some #[0,0,0,65,0,6]

theorem rejected : ¬ LinkRoutes.Apart collision := by
  intro free
  have different := (List.pairwise_cons.mp free).1 (stores dir.pieces)
    (by simp) (4,0) List.mem_cons_self (4,0) (by decide)
  exact different rfl

#print axioms placed
#print axioms overwritten
#print axioms rejected
end LinkReference.Equivalence.DriverWriterApart.Controls
