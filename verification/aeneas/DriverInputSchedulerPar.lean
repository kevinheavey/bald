import DriverInputSchedulerDrain
import ParLaws

/-! The iterator inside the last spawn of largest_first. Use the same
range, filter drive and eachAt as ParModel.for_each_par. Observe the
index passed to the closure, independent of its child Par. The model's
write-back for mutable slices is not a model of shared OnceLock. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Scheduler
open DirectInputOrder (Index expandInputs)
open Aeneas Aeneas.Std Result bald_par

variable {paths : List String}

def number (fits : paths.length ≤ Std.Usize.max) (i : Index paths) : Std.Usize :=
  Usize.ofNatCore i.val (by scalar_tac)

def bounds (fits : paths.length ≤ Std.Usize.max) : core.ops.range.Range Std.Usize :=
  ⟨0#usize,Usize.ofNatCore paths.length (by scalar_tac)⟩

theorem indices (fits : paths.length ≤ Std.Usize.max) :
    rayon.range.IterUsize.items (bounds fits) =
      (List.finRange paths.length).map (number fits) := by
  apply List.ext_getElem
  · simp [rayon.range.IterUsize.items,bounds]
  · intro k h h'
    simp [rayon.range.IterUsize.items,bounds,number]
    rfl

def late (early : List (Index paths)) (u : Std.Usize) : Bool :=
  if h : u.val < paths.length then !mark early ⟨u.val,h⟩ else false

def predicate (early : List (Index paths)) : core.ops.function.Fn Unit Std.Usize Bool :=
  ⟨⟨⟨fun _ u => ok (late early u)⟩,fun _ u => ok (late early u,())⟩,fun _ u => ok (late early u)⟩

private theorem choose (p : Std.Usize → Bool) (xs : List Std.Usize) :
    chosen (fun x => ok (p x)) xs = ok (xs.filter p) := by
  unfold chosen kept
  simp only [bind_ok]
  rw [ParLaws.each_pure _ (fun x => if p x then some x else none) _ (fun _ _ => rfl)]
  simp only [bind_ok]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp at ih
    cases e : p x <;> simp [e,ih]

abbrev filtered (early : List (Index paths)) :=
  rayon.iter.filter.Filter.Insts.RayonIterParallelIterator
    rayon.range.IterUsize.Insts.RayonIterParallelIteratorUsize (predicate early)

theorem dispatch (par : Par) (fits : paths.length ≤ Std.Usize.max)
    (early : List (Index paths)) :
    ParLaws.Gives (filtered early) ⟨⟨par,bounds fits⟩,()⟩ ((rest early).map (number fits)) := by
  apply ParLaws.gives_filter (predicate early) () (ParLaws.gives_range par (bounds fits))
  change chosen (fun u => ok (late early u)) _ = _
  rw [choose,indices,List.filter_map]
  have same : late early ∘ number fits = fun i => !mark early i := by
    funext i
    simp [late,number,i.isLt]
  rw [same]
  rfl

/-- Trace each visit as a checked operand position. An out-of-bounds
number would fail the whole trace, never silently discard work. -/
def plan (par : Par) (fits : paths.length ≤ Std.Usize.max)
    (early : List (Index paths)) : Result (List (List (Index paths))) := do
  let items ← (filtered early).drive ⟨⟨par,bounds fits⟩,()⟩
  let batch ← eachAt (fun _ u =>
    if h : u.val < paths.length then ok (⟨u.val,h⟩ : Index paths) else fail .panic) 0 items.all
  ok (early.map (fun i => [i]) ++ [batch])

private theorem traceAt (fits : paths.length ≤ Std.Usize.max) (xs : List (Index paths)) (k : Nat) :
    eachAt (fun _ (u : Std.Usize) =>
      if h : u.val < paths.length then ok (⟨u.val,h⟩ : Index paths) else fail .panic)
      k (xs.map (number fits)) = ok xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,eachAt,ih]
    simp [number,i.isLt]

theorem planned (par : Par) (fits : paths.length ≤ Std.Usize.max)
    (early : List (Index paths)) : plan par fits early = ok (jobs early) := by
  obtain ⟨items,drive,all⟩ := dispatch par fits early
  unfold plan
  rw [drive,bind_ok,all,traceAt,bind_ok]
  rfl

/-- The jobs fed to Run come from the actual ParModel drive. No
coverage, distinct paths, worker successes or priority order required. -/
theorem production {T : LinkRoutes.Types} (front : Front T) (disk : CoreLink.Files)
    (x : Settings T) (par : Par) (fits : paths.length ≤ Std.Usize.max)
    (bytes : Index paths → Nat) {spawned writes n panic}
    (made : plan par fits (priority false bytes) = ok spawned)
    (run : Run spawned writes n panic) (joined : Joined spawned.length n panic) :
    writes.Nodup ∧ (∀ i : Index paths, i ∈ writes) ∧
    (drain (worker front disk x paths) writes).bind (fun rows => rows.mapM id) =
      expand front disk x paths := by
  rw [planned,ok.injEq] at made
  subst spawned
  exact ⟨once _ _ run joined,covered run joined,(joinedDrain front disk x run joined).2⟩

/-- Indexed range.map(...).collect() in the sizing pass. Values may
include an absent stat or a worker error. -/
def applyAt {α : Type} (f : Std.Usize → α) : core.ops.function.Fn Unit Std.Usize α :=
  ⟨⟨⟨fun _ u => ok (f u)⟩,fun _ u => ok (f u,())⟩,fun _ u => ok (f u)⟩

theorem collected {α : Type} (par : Par) (fits : paths.length ≤ Std.Usize.max)
    (f : Std.Usize → α) :
    ∃ v, rayon.iter.ParallelIterator.collect.default
      (rayon.iter.map.Map.Insts.RayonIterParallelIterator
        rayon.range.IterUsize.Insts.RayonIterParallelIteratorUsize (applyAt f))
      (alloc.vec.Vec.Insts.RayonIterFromParallelIterator α) ⟨⟨par,bounds fits⟩,()⟩ = ok v ∧
      v.val = ((List.finRange paths.length).map (number fits)).map f := by
  apply ParLaws.collect_ok
  · apply ParLaws.gives_map (applyAt f) () (ParLaws.gives_range par (bounds fits))
    rw [indices]
    exact ParLaws.each_pure _ f _ (fun _ _ => rfl)
  · simpa using fits

/-- When no large file qualified, enumerate the collected sizes. -/
theorem enumerateSizes {α : Type} (par : Par) (v : alloc.vec.Vec α)
    (fits : paths.length ≤ Std.Usize.max) (len : v.val.length = paths.length) :
    ∃ rows, ParLaws.Gives
      (rayon.iter.enumerate.Enumerate.Insts.RayonIterParallelIteratorPairUsizeClause0_Clause0_Item
        (rayon.vec.IntoIter.Insts.RayonIterIndexedParallelIterator α)) ⟨⟨par,v⟩⟩ rows ∧
      rows.map (·.2) = v.val ∧ rows.map (·.1.val) = List.range' 0 paths.length := by
  obtain ⟨rows,run,values,places⟩ := ParLaws.numbered_ok v.val 0 (by omega)
  rw [len] at places
  exact ⟨rows,ParLaws.gives_enumerate (ParLaws.gives_vec par v) run,values,places⟩

#print axioms indices
#print axioms dispatch
#print axioms planned
#print axioms production
#print axioms collected
#print axioms enumerateSizes
end LinkReference.Equivalence.DriverProductionRoot.Scheduler
