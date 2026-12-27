import DriverProductionRoot

/-! The job boundary of bald-input-largest-first/src/lib.rs. A job here is
one spawn_fifo closure, not one thread. All but one hold one index each.
The remaining job runs a non-short-circuiting filtered for_each_par.
The ParLaws connection for its indices is in DriverInputSchedulerPar.

This is a contract for the vendored bald-rayon-core (scope/mod.rs,
heap_job_ref, execute_job_closure and complete), not a proof of its unsafe
implementation. Charge once per spawn, retire a pending job at most once,
and wait for zero after the parent has retired. A panic also retires a job
but is rethrown before drain. We may list spawns first since the parent
keeps the scope alive. Lists record jobs in retirement order, not the
wall-clock order of individual writes. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Scheduler
open DirectInputOrder (Index expandInputs)

variable {ι : Type}

/-- A finite observation can stop with jobs still pending. The final two
fields count retirements and record whether any closure panicked. -/
inductive Run : List (List ι) → List ι → Nat → Bool → Prop where
  | stop (pending) : Run pending [] 0 false
  | retire (before after : List (List ι)) (job : List ι) (panic : Bool)
      {writes n threw} (rest : Run (before ++ after) writes n threw) :
      Run (before ++ job :: after) ((if panic then [] else job) ++ writes)
        (n+1) (panic || threw)

/-- The parent's own increment and retirement cancel. -/
def Joined (spawns retired : Nat) (panic : Bool) : Prop :=
  spawns - retired = 0 ∧ panic = false

theorem accounted {jobs : List (List ι)} {writes n panic}
    (r : Run jobs writes n panic) (h : Joined jobs.length n panic) :
    writes.Perm jobs.flatten := by
  induction r with
  | stop pending =>
    simp [Joined] at h
    simp [h]
  | retire before after job panic rest ih =>
    simp [Joined] at h
    obtain ⟨count,rfl,rfl⟩ := h
    have p := ih ⟨by simp; omega,rfl⟩
    have move : (job :: (before ++ after)).Perm (before ++ job :: after) :=
      List.perm_cons_append_cons job (.refl _)
    exact (p.append_left job).trans move.flatten

theorem possible (jobs : List (List ι)) :
    Run jobs jobs.flatten jobs.length false := by
  induction jobs with
  | nil => exact .stop []
  | cons j js ih => exact .retire [] js j false ih

variable {paths : List String}

/-- Scheduling policy only. The coverage argument works for *any* list
of priorities, including different tie orders and failed stats. -/
def priority (serial : Bool) (bytes : Index paths → Nat) : List (Index paths) :=
  if serial || paths.length < 64 then [] else
    (((List.finRange paths.length).filter (fun i => bytes i >= 16777216)).mergeSort
      (fun i j => bytes i > bytes j || (bytes i == bytes j && i.val ≤ j.val))).take 32

/-- The repeated early[index] = true assignments, initially all false. -/
def mark (early : List (Index paths)) (i : Index paths) : Bool :=
  early.foldl (fun old j => if i = j then true else old) false

theorem marked (early : List (Index paths)) (i : Index paths) :
    mark early i = true ↔ i ∈ early := by
  suffices ∀ b : Bool, early.foldl (fun old j => if i = j then true else old) b = true ↔
      b = true ∨ i ∈ early by simpa [mark] using this false
  induction early with
  | nil => simp
  | cons j js ih =>
    intro b
    rw [List.foldl_cons,ih]
    by_cases h : i = j <;> simp [h]

def rest (early : List (Index paths)) :=
  (List.finRange paths.length).filter fun i => !mark early i

/-- For an empty priority list this is the single indexed map, with no
actual scope or Once needed. -/
def jobs (early : List (Index paths)) := early.map (fun i => [i]) ++ [rest early]

theorem partition (early : List (Index paths)) :
    (jobs early).flatten = early ++ rest early := by
  simp [jobs]
  induction early with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem covered {early : List (Index paths)} {writes n panic}
    (r : Run (jobs early) writes n panic) (h : Joined (jobs early).length n panic)
    (i : Index paths) : i ∈ writes := by
  rw [(accounted r h).mem_iff,partition]
  by_cases m : i ∈ early
  · exact List.mem_append_left _ m
  · have no : mark early i = false := by
      exact Bool.eq_false_iff.mpr (fun h => m ((marked _ _).mp h))
    simp [rest,no,List.mem_finRange]

theorem once (serial : Bool) (bytes : Index paths → Nat) {writes n panic}
    (r : Run (jobs (priority serial bytes)) writes n panic)
    (h : Joined (jobs (priority serial bytes)).length n panic) : writes.Nodup := by
  apply (accounted r h).symm.nodup
  rw [partition]
  apply List.nodup_append.mpr
  refine ⟨?_,(List.nodup_finRange _).filter _,?_⟩
  · unfold priority
    split
    · simp
    · exact ((List.mergeSort_perm _ _).symm.nodup ((List.nodup_finRange _).filter _)).take
  · rintro i m j f rfl
    have bad := (List.mem_filter.mp f).2
    simp [(marked _ _).mpr m] at bad

theorem scheduledJoin {T : LinkRoutes.Types} (front : Front T) (disk : CoreLink.Files)
    (x : Settings T) {early : List (Index paths)} {writes n panic}
    (r : Run (jobs early) writes n panic) (h : Joined (jobs early).length n panic) :
    expandInputs (worker front disk x paths) writes = expand front disk x paths :=
  scheduled front disk x paths writes (covered r h)

#print axioms accounted
#print axioms possible
#print axioms marked
#print axioms partition
#print axioms covered
#print axioms once
#print axioms scheduledJoin
end LinkReference.Equivalence.DriverProductionRoot.Scheduler
