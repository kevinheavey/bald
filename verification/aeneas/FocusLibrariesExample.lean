import FocusLibraries
import FocusLibrariesCases
import Evaluate

/-! Nothing refers to the definition of the first library. An input refers to that of the second one. -/
open Aeneas Aeneas.Std Result bald_resolve_demand_state
namespace FocusLibrariesCases

private def words {T : Type} (l : List T) (h : l.length ≤ 100 := by decide) : alloc.vec.Vec T := .from l (by scalar_tac)
private def none_ : Std.Usize := core.num.Usize.MAX

/-- Two names, the second of which input 4 refers to. -/
private def two : FirstSeen := { seen with reference := words [none_,4#usize], common := words [none_,none_] }
private def shared : Slice Bool := (Array.repeat 2#usize false).to_slice
private def first : alloc.vec.Vec Std.Usize := words [0#usize]
private def second : alloc.vec.Vec Std.Usize := words [1#usize]

private theorem four : ¬ 4#usize = core.num.Usize.MAX := fun h => by
  have := congrArg UScalar.val h
  simp only [core.num.Usize.MAX] at this
  scalar_tac

/-- What `focus` asks about each name. -/
private theorem asked :
    focus.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call two 0#usize = ok false ∧
    focus.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call two 1#usize = ok true ∧
    FirstSeen.unreferenced.closure.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool.call_mut (two,shared) 0#usize = ok (true,(two,shared)) ∧
    FirstSeen.unreferenced.closure.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool.call_mut (two,shared) 1#usize = ok (false,(two,shared)) := by
  have r0 : two.reference.index_usize 0#usize = ok none_ := rfl
  have r1 : two.reference.index_usize 1#usize = ok 4#usize := rfl
  have c0 : two.common.index_usize 0#usize = ok none_ := rfl
  have s0 : shared.index_usize 0#usize = ok false := rfl
  simp [focus.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call,
    FirstSeen.unreferenced.closure.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool.call_mut,r0,r1,c0,s0,four,none_]
  exact ⟨fun h => absurd h (by scalar_tac),rfl,rfl⟩

run_def used0 : focus.closure_2.Insts.CoreOpsFunctionFnTupleShared6SliceUsizeVecU32.call two (alloc.vec.Vec.deref first) using asked.1
run_def used1 : focus.closure_2.Insts.CoreOpsFunctionFnTupleShared6SliceUsizeVecU32.call two (alloc.vec.Vec.deref second) using asked.2.1
run_def never0 : FirstSeen.unreferenced two (alloc.vec.Vec.deref first) shared using asked.2.2.1
run_def never1 : FirstSeen.unreferenced two (alloc.vec.Vec.deref second) shared using asked.2.2.2

private theorem first_run : focus.closure_3.Insts.CoreOpsFunctionFnTupleShared4VecUsizePairBoolVecU32.call ((two,shared),two) first =
    ok (true,used0) := (Straight.pass never0_run _).trans (Straight.pass used0_run _)
private theorem second_run : focus.closure_3.Insts.CoreOpsFunctionFnTupleShared4VecUsizePairBoolVecU32.call ((two,shared),two) second =
    ok (false,used1) := (Straight.pass never1_run _).trans (Straight.pass used1_run _)

open Classical in
theorem second_needed (par : bald_par.Par) : ∃ a b, focus par two (Array.make 2#usize [first,second]).to_slice shared = ok (a,b) ∧
    a.val = [true,false] ∧ b.val.map (·.val) = [[],[0#u32]] := by
  have apart : second ≠ first := fun h => absurd (congrArg (·.val) h) (by decide)
  obtain ⟨a,b,run,left,right⟩ := FocusLibraries.in_order two (Array.make 2#usize [first,second]).to_slice shared (fun l => decide (l = first))
    (fun l => if l = first then used0 else used1) (by
      intro library m
      have : library = first ∨ library = second := by simpa using m
      rcases this with rfl | rfl
      · simpa using first_run
      · simpa [apart] using second_run) par
  exact ⟨a,b,run,by rw [left]; simp [apart],by rw [right]; simp [apart]; exact ⟨rfl,rfl⟩⟩

#print axioms second_needed
end FocusLibrariesCases
