import LinkObjects

/-! Preserve input order for ordinary contributions and equal priorities.
No extra sort is needed in a job without function pointer arrays. -/
namespace LinkObjects

def byPriority (a b : Part) := decide (LinkArrays.order a.name ≤ LinkArrays.order b.name)
def prioritize (ps : List Part) := ps.mergeSort byPriority

def priorityPlan (ps : List Part) :=
  if ps.any (fun p => (LinkArrays.classify p.name).isSome) then ps.mergeSort byPriority else ps

theorem input_order {ps : List Part} (none : ∀ p ∈ ps, LinkArrays.classify p.name = Option.none) :
    prioritize ps = ps := by
  apply List.mergeSort_of_pairwise
  refine List.pairwise_of_forall_mem_list fun a am b bm => ?_
  simp [byPriority,LinkArrays.order,none a am,none b bm]

@[csimp] theorem priority_plan : prioritize = priorityPlan := by
  funext ps
  unfold priorityPlan
  split
  · rfl
  rename_i empty
  simp only [Bool.not_eq_true,List.any_eq_false,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] at empty
  exact input_order empty

end LinkObjects
