import DriverInputScheduler

/-! Once::set ignores a rejected second write. A worker's Err still
initializes its cell. The expect on into_inner is outside that Result,
so an absent cell anywhere (even after Err) prevents a normal drain. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Scheduler
open DirectInputOrder (Index expandInputs)

variable {paths : List String} {α : Type}

def publish (w : Index paths → Option α) (writes : List (Index paths))
    (start : Index paths → Option (Option α)) :=
  writes.foldl (fun slots i j =>
    if j = i then (slots j).or (some (w i)) else slots j) start

theorem cell (w : Index paths → Option α) (writes : List (Index paths))
    (start : Index paths → Option (Option α)) (i : Index paths) :
    publish w writes start i =
      if i ∈ writes then (start i).or (some (w i)) else start i := by
  induction writes generalizing start with
  | nil => simp [publish]
  | cons j js ih =>
    unfold publish at *
    rw [List.foldl_cons,ih]
    by_cases h : i = j
    · subst j
      cases start i <;> simp
    · simp [h]

def drain (w : Index paths → Option α) (writes : List (Index paths)) : Option (List (Option α)) :=
  (List.finRange paths.length).mapM (publish w writes (fun _ => none))

private theorem hole {ι : Type} (f : ι → Option α) (xs : List ι)
    {i} (m : i ∈ xs) (bad : f i = none) : xs.mapM f = none := by
  induction xs with
  | nil => cases m
  | cons j js ih =>
    rcases List.mem_cons.mp m with eq | mem
    · subst j; simp [List.mapM_cons,bad]
    · rw [List.mapM_cons,ih mem]
      cases f j <;> rfl

theorem missing (w : Index paths → Option α) {writes : List (Index paths)}
    {i} (lost : i ∉ writes) : drain w writes = none :=
  hole _ _ (List.mem_finRange i) (by rw [cell,ite_eq_right lost])

theorem drained (w : Index paths → Option α) {writes : List (Index paths)}
    (all : ∀ i, i ∈ writes) :
    drain w writes = some ((List.finRange paths.length).map w) := by
  have full : publish w writes (fun _ => none) = fun i => some (w i) := by
    funext i
    rw [cell,ite_eq_left (all i)]
    rfl
  unfold drain
  rw [full]
  generalize List.finRange paths.length = xs
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [List.mapM_cons,ih]

/-- Independent of any dispatch model, even a hypothetical dropped job
cannot yield a normal Rust vector by skipping the missing cell. -/
theorem observed {w : Index paths → Option α} {writes rows}
    (ok : drain w writes = some rows) : ∀ i, i ∈ writes := by
  intro i
  by_cases m : i ∈ writes
  · exact m
  · rw [missing w m] at ok
    cases ok

/-- Collapse worker errors only after checking every slot. -/
theorem collapse (w : Index paths → Option α) (writes : List (Index paths)) :
    (drain w writes).bind (fun rows => rows.mapM id) = expandInputs w writes := by
  by_cases all : ∀ i, i ∈ writes
  · rw [drained w all]
    have same : DirectInputOrder.fill w writes (fun _ => none) = w := by
      funext i
      rw [DirectInputOrder.filled,ite_eq_left (all i)]
    unfold expandInputs
    rw [same,Option.bind_some]
    generalize List.finRange paths.length = xs
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [List.mapM_cons,ih]
  · obtain ⟨i,m⟩ := Classical.not_forall.mp all
    rw [missing w m]
    symm
    exact hole _ _ (List.mem_finRange i) (by rw [DirectInputOrder.filled,ite_eq_right m])

variable {T : LinkRoutes.Types} (front : Front T) (disk : CoreLink.Files) (x : Settings T)

theorem joinedDrain {early : List (Index paths)} {writes n panic}
    (r : Run (jobs early) writes n panic) (h : Joined (jobs early).length n panic) :
    drain (worker front disk x paths) writes =
      some ((List.finRange paths.length).map (worker front disk x paths)) ∧
    (drain (worker front disk x paths) writes).bind (fun rows => rows.mapM id) =
      expand front disk x paths :=
  ⟨drained _ (covered r h),(collapse _ _).trans (scheduledJoin front disk x r h)⟩

/-- A second route for arbitrary interleavings of real slot writes.
No retirement or scheduling premise, just the result of the indexed
expect drain. This also handles a vector containing errors. -/
theorem openedDrain (tail : LinkRoutes.Calls T) {args paths : List String}
    (cmd : front.command disk args = some (x,paths)) {writes rows}
    (ok : drain (worker front disk x paths) writes = some rows) :
    (calls front tail).openInputs disk args = (rows.mapM id).map (x,·) := by
  rw [opened front tail cmd,← scheduled front disk x paths writes (observed ok),
    ← collapse,ok]
  rfl

#print axioms cell
#print axioms missing
#print axioms drained
#print axioms observed
#print axioms collapse
#print axioms joinedDrain
#print axioms openedDrain
end LinkReference.Equivalence.DriverProductionRoot.Scheduler
