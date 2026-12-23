import ResolveDemandState
import ParLaws
import Straight

/-! The two lists of `focus` hold an answer for each library, in the libraries' order. -/
open Aeneas Aeneas.Std Result bald_resolve_demand_state
namespace FocusLibraries

/-- For any answers of the two queries about each library. -/
theorem in_order (seen : FirstSeen) (slots : Slice (alloc.vec.Vec Std.Usize)) (shared : Slice Bool)
    (never : alloc.vec.Vec Std.Usize → Bool) (used : alloc.vec.Vec Std.Usize → alloc.vec.Vec Std.U32)
    (answers : ∀ library ∈ slots.val, focus.closure_3.Insts.CoreOpsFunctionFnTupleShared4VecUsizePairBoolVecU32.call
      ((seen,shared),seen) library = ok (never library,used library)) (par : bald_par.Par) :
    ∃ a b, focus par seen slots shared = ok (a,b) ∧ a.val = slots.val.map never ∧ b.val = slots.val.map used := by
  have mapped := ParLaws.gives_map focus.closure_3.Insts.CoreOpsFunctionFnTupleShared4VecUsizePairBoolVecU32 ((seen,shared),seen) (ParLaws.gives_iter par slots)
    (ParLaws.each_pure _ (fun library => (never library,used library)) slots.val answers)
  obtain ⟨a,b,run,left,right⟩ := ParLaws.unzip_ok (newA := alloc.vec.Vec.Insts.CoreDefaultDefault Bool)
    (newB := alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec Std.U32)) mapped rfl rfl (by simp)
  refine ⟨a,b,?_,by rw [left,List.map_map]; rfl,by rw [right,List.map_map]; rfl⟩
  refine (Straight.pass rfl _).trans ((Straight.pass rfl _).trans run)

#print axioms in_order
end FocusLibraries
