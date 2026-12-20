/-!
The last occurrence in a validation slot decides its error. Different
spellings can share one slot. The specification looks forward from an
occurrence, while the online algorithm only retains outstanding errors.
-/
namespace CliDeferred

variable {K E : Type} [DecidableEq K]

abbrev Occurrence (K E : Type) := K × Option E
abbrev Pending (K E : Type) := List (K × E)

def record (o : Occurrence K E) : Pending K E :=
  match o.2 with
  | none => []
  | some e => [(o.1, e)]

def replace (q : Pending K E) (k : K) := q.filter (fun entry => entry.1 != k)

def update (q : Pending K E) (o : Occurrence K E) := replace q o.1 ++ record o

/-- Keep an error exactly when its slot has no later occurrence. -/
def survivors : List (Occurrence K E) → Pending K E
  | [] => []
  | o :: os =>
    if os.any (fun later => later.1 == o.1) then survivors os
    else record o ++ survivors os

def untouched (os : List (Occurrence K E)) (q : Pending K E) :=
  q.filter fun x => !(os.any fun o => o.1 == x.1)

theorem earlier (os : List (Occurrence K E)) (o : Occurrence K E) (q : Pending K E) :
    untouched os (replace q o.1) = untouched (o :: os) q := by
  simp only [untouched, replace, List.filter_filter, List.any_cons]
  congr 1
  funext x
  have eq : (x.1 == o.1) = (o.1 == x.1) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]
  simp only [bne, Bool.not_or, eq, Bool.and_comm]

theorem newest (os : List (Occurrence K E)) (o : Occurrence K E) :
    untouched os (record o) ++ survivors os = survivors (o :: os) := by
  rcases o with ⟨k, _ | e⟩ <;>
    cases h : os.any (fun later => later.1 == k) <;>
    simp [record, untouched, survivors, h]

/-- No bound on simultaneous errors, occurrences or the number of slots. -/
theorem history (os : List (Occurrence K E)) (q : Pending K E) :
    os.foldl update q = untouched os q ++ survivors os := by
  induction os generalizing q with
  | nil =>
    simp [untouched, survivors]
    exact (List.filter_eq_self.mpr (by simp)).symm
  | cons o os ih =>
    rw [List.foldl_cons, ih, update]
    have dist (a b : Pending K E) :
        untouched os (a ++ b) = untouched os a ++ untouched os b := List.filter_append a b
    rw [dist, earlier, List.append_assoc, newest]

theorem first_error (os : List (Occurrence K E)) :
    (os.foldl update []).head? = (survivors os).head? := by
  simp [history, untouched]

end CliDeferred
