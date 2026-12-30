import SframeInputs

/-! File 7 has three sections. The first is placed elsewhere, the second is empty, and the third is an input of the table in section 3. -/
open Aeneas Aeneas.Std Result bald_layout_bin_sframe
open core.iter.traits.iterator
namespace SframeInputsExample
open SframeInputs

/-- The sizes. There is none for the first section, whose size is not asked for. -/
def size (i : Std.Usize) : Std.U64 := if i = 2#usize then 9#u64 else 0#u64
def asked (i : Std.Usize) : Result Std.U64 := if i = 0#usize then fail .panic else ok (size i)
def sizes : core.ops.function.Fn Unit Std.Usize Std.U64 where
  FnMutInst := { FnOnceInst := { call_once := fun _ i => asked i }, call_mut := fun s i => do let n ← asked i; ok (n,s) }
  call := fun _ i => asked i
def rows : alloc.vec.Vec Item := .from [(0#usize,⟨~~~4#u32,0#u64⟩),(1#usize,⟨~~~3#u32,0#u64⟩),(2#usize,⟨~~~3#u32,8#u64⟩)] (by simp; scalar_tac)

theorem tables_example : ∃ m id, tables (IteratorVecIntoIter Item) sizes 7#usize rows 3#u32 () = ok m ∧ Names 7#usize 2#usize id ∧
    (IteratorMap (IteratorFilter (IteratorFilter (IteratorVecIntoIter Item)
      (tables.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairUsizeShared0PlacementBool (IteratorVecIntoIter Item) sizes))
      (tables.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1PairUsizeShared0PlacementBool (IteratorVecIntoIter Item) sizes))
      (tables.closure_2.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PlacementInputSectionId (IteratorVecIntoIter Item) sizes)).Yields m [id] := by
  obtain ⟨m,ids,run,yields,named⟩ := tables_exact (IteratorVecIntoIter Item) sizes 7#usize rows rows.val (.ofVec rows) 3#u32 () size
    (fun r m on => by
      simp only [rows,alloc.vec.Vec.from_val,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl | rfl
      · exact absurd on (by decide +kernel)
      · rfl
      · rfl)
    (by scalar_tac) (fun r m => by
      simp only [rows,alloc.vec.Vec.from_val,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl | rfl <;> scalar_tac)
  rw [show ((rows.val.filter fun r => placed 3#u32 r.2 && decide (size r.1 ≠ 0#u64)).map (·.1)) = [2#usize] from by simp only [rows,alloc.vec.Vec.from_val]; decide +kernel] at named
  cases named with
  | cons one rest => cases rest; exact ⟨m,_,run,one,yields⟩

#print axioms tables_example
end SframeInputsExample
