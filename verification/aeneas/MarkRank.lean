import MarkLayout

/-! The index of a live function is the number of live coordinates
strictly before it, across objects and within its own object. -/
open Aeneas Aeneas.Std
namespace Wasm.Marks

instance : DecidableRel earlier := fun x y => by unfold earlier; infer_instance

def rank (xs : List Point) (q : Point) := (xs.filter (fun x => decide (earlier x q))).length

theorem behind {p q : Point} (h : earlier p q) : ¬ earlier q p := by
  unfold earlier at *
  omega

theorem indexOf {xs : List Point} (order : xs.Pairwise earlier) (q : Point) :
    xs[rank xs q]? = some q ↔ q ∈ xs := by
  constructor
  · exact List.mem_of_getElem?
  · intro mem
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem mem
    rw [List.pairwise_append] at order
    have all : pre.filter (fun x => decide (earlier x q)) = pre := by
      apply List.filter_eq_self.mpr
      intro p h
      exact decide_eq_true (order.2.2 p h q (by simp))
    have none : (q::post).filter (fun x => decide (earlier x q)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro p h
      have later := (List.pairwise_cons.mp order.2.1).1
      rcases List.mem_cons.mp h with rfl | t
      · simp [earlier]
      · simp [behind (later p t)]
    simp [rank,List.filter_append,all,none]

theorem atRank {ds : List Cell} {ws : List Std.U64} (shape : Shape ds ws) (q : Point) :
    let xs := table 0 ds ws
    xs[rank xs q]? = some q ↔ live ds ws q = true := by
  dsimp only
  rw [indexOf (sorted 0 ds ws)]
  simpa using address ds ws 0 q.1 q.2 shape.padding

theorem once (ds : List Cell) (ws : List Std.U64) :
    (table 0 ds ws).Nodup :=
  (sorted 0 ds ws).imp (by intro p q h e; subst q; exact behind h h)

#print axioms behind
#print axioms indexOf
#print axioms atRank
#print axioms once
end Wasm.Marks
