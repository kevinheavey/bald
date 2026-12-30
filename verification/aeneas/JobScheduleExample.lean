import JobSchedule
import JobScheduleCases

/-! The files of `JobScheduleCases`, each in a chunk of its own, for sections that the file stores in reverse. -/
open Aeneas Aeneas.Std Result bald_output_build JobScheduleCases
namespace JobScheduleExample

def first : List Input := [⟨0#usize,0#u32,0#u64,1#u64⟩,⟨1#usize,2#u32,0#u64,4#u64⟩,⟨2#usize,0#u32,0#u64,3#u64⟩]
/-- Its first copy is of no bytes. -/
def second : List Input := [⟨0#usize,1#u32,0#u64,0#u64⟩,⟨1#usize,2#u32,0#u64,2#u64⟩,⟨2#usize,0#u32,0#u64,7#u64⟩]

/-- Five copies are scheduled: first the two for section 2, which comes first in the file, and then the three for section 0. -/
theorem scheduled : ∃ (order : List Std.U32) (files : List Staged) (spans : alloc.vec.Vec bald_output_apply_types.JobSpan) (total : Std.Usize),
    schedule offsets () 3#usize [[first],[second]] = ok (files,spans,total) ∧ order.Pairwise (fun a b => (offsets.place a).val ≤ (offsets.place b).val) ∧
      (order.map (·.val)).Perm [0,2] ∧ total.val = 5 := by
  obtain ⟨order,files,spans,total,run,sorted,which,_,count,_⟩ := schedule_is_the_serial_order offsets () offsets.place (fun _ => rfl) 3#usize (by decide) [[first],[second]]
    (by
      intro c c_ f f_
      simp only [List.mem_cons,List.not_mem_nil,or_false] at c_
      rcases c_ with rfl | rfl <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at f_ <;> subst f_ <;>
        exact ⟨by simp [first,second]; scalar_tac,by simp [first,second]; scalar_tac⟩)
    (by have : ([[first],[second]].flatten.map copies).flatten.length = 5 := by decide
        rw [this]; scalar_tac)
  exact ⟨order,files,spans,total,run,sorted,which.trans (by decide),count.trans (by decide)⟩

#print axioms scheduled
end JobScheduleExample
