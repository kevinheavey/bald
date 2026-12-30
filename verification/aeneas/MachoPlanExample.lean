import MachoLinkeditPlan
import RunForward

/-! The plan for a `__LINKEDIT` of 24 bytes at 64 with two tables and a gap between them. -/
open Aeneas Aeneas.Std Result
open bald_macho_linkedit
open MachoLinkeditPlan (Piece Job render tile)
namespace MachoPlanExample

def pieces : List Piece := [(64,[1#u8,2#u8,3#u8]),(67,[]),(72,[4#u8,5#u8,6#u8,7#u8])]
def spans : Slice (Std.Usize × Std.Usize) := .from [(64#usize,3#usize),(67#usize,0#usize),(72#usize,4#usize)] (by simp; scalar_tac)

theorem planned : ∃ jobs, plan_append 0#usize 64#usize spans 24#usize = ok jobs ∧ jobs.map (·.val.flatMap (render pieces)) =
    some ([1#u8,2#u8,3#u8] ++ List.replicate 5 0#u8 ++ [4#u8,5#u8,6#u8,7#u8] ++ List.replicate 12 0#u8) := by
  obtain ⟨r,run⟩ : ∃ r, plan_append 0#usize 64#usize spans 24#usize = ok r := by
    forward [plan_append,plan_append_loop,plan_append_loop.body,put_chunks,put_chunks_loop,put_chunks_loop.body,spans]
  refine ⟨r,run,?_⟩
  rw [MachoLinkeditPlan.plan_exact (pieces := pieces) (by simp [spans,pieces]) run]
  simp [tile,pieces]

#print axioms planned
end MachoPlanExample
