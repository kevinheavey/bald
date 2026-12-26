import DriverThreadsReplay

/-! Ordered writer jobs for the parallel output call in LinkRoutes.act.
The log records globally visible stores in order and a return from each job.
This models the synchronization contract, without proving Rust memory ordering.
The caller supplies the starting file. -/
namespace DriverJobJoin
open LinkRoutes DriverThreads

abbrev Action := Option (Nat × UInt8)
abbrev Event := Nat × Action
abbrev Queue := List (List Action)

/-- Each position is permanent. Even an empty writer must report completion. -/
def jobs (ws : List Stores) : Queue :=
  ws.map fun w => w.map some ++ [none]

/-- A store must match the next store of its job. A return consumes its
last token. Unknown and already completed indices have no next token.
Only the terminal barrier can succeed, with no unconsumed tokens. -/
def joined : Queue → List Event → Bool
  | q, [] => q.all List.isEmpty
  | q, (i,a) :: es =>
    match q[i]?.getD [] with
    | [] => false
    | x :: xs => a == x && joined (q.set i xs) es

def history (i : Nat) (es : List Event) : List Action :=
  es.filterMap fun (j,a) => if i = j then some a else none

private theorem empty {q : Queue} (h : q.all List.isEmpty = true) (i : Nat) :
    q[i]?.getD [] = [] := by
  cases e : q[i]? with
  | none => rfl
  | some xs =>
    have := List.all_eq_true.mp h xs (List.mem_of_getElem? e)
    simpa using this

private theorem next {q : Queue} {i : Nat} {a : Action} {es : List Event}
    (h : joined q ((i,a) :: es) = true) :
    ∃ xs, q[i]? = some (a :: xs) ∧ joined (q.set i xs) es = true := by
  cases e : q[i]? with
  | none => simp [joined, e] at h
  | some xs =>
    cases xs with
    | nil => simp [joined, e] at h
    | cons x xs =>
      simp [joined, e] at h
      exact ⟨xs, by rw [h.1], h.2⟩

theorem history_eq {q : Queue} {es : List Event} (h : joined q es = true) (i : Nat) :
    history i es = q[i]?.getD [] := by
  induction es generalizing q with
  | nil => exact (empty h i).symm
  | cons event es ih =>
    obtain ⟨j,a⟩ := event
    obtain ⟨xs, atJob, more⟩ := next h
    have tail := ih more
    unfold history at tail ⊢
    by_cases eq : i = j
    · subst j
      obtain ⟨bound,head⟩ := List.getElem?_eq_some_iff.mp atJob
      simp [tail, bound, head]
    · simpa [List.getElem?_set, eq, Ne.symm eq] using tail

/-- Exactly one return after all of this index's stores, even when
different jobs have identical store lists. -/
theorem completion {ws : List Stores} {es : List Event} (h : joined (jobs ws) es = true)
    {i : Nat} {w : Stores} (atJob : ws[i]? = some w) :
    history i es = w.map some ++ [none] := by
  simp [history_eq h, jobs, atJob]

def pending (q : Queue) : List Stores := q.map (List.filterMap id)

def stores (es : List Event) : Stores := es.filterMap Prod.snd

/-- Dispatch exactly the observed store indices. Returns issue no stores. -/
def indices (es : List Event) : List Nat :=
  es.filterMap fun (i,a) => a.map fun _ => i

private theorem pop {q : Queue} {i : Nat} {a : Action} {xs : List Action}
    (atJob : q[i]? = some (a :: xs)) :
    match a with
    | none => pending q = pending (q.set i xs)
    | some x => pull 1 i (pending q) = ([x], pending (q.set i xs)) := by
  induction i generalizing q with
  | zero =>
    cases q with
    | nil => simp at atJob
    | cons w q =>
      simp at atJob
      subst w
      cases a <;> rfl
  | succ i ih =>
    cases q with
    | nil => simp at atJob
    | cons w q =>
      have recEq := ih (q := q) atJob
      cases a <;> simp only [pending, List.map_cons, List.set_cons_succ, pull] at recEq ⊢ <;>
        rw [recEq]

private theorem drained {q : Queue} (h : q.all List.isEmpty = true) :
    (pending q).flatten = [] := by
  induction q with
  | nil => rfl
  | cons w q ih =>
    simp at h
    rw [h.1]
    exact ih (by simpa using h.2)

private theorem schedule {q : Queue} {es : List Event} (h : joined q es = true) :
    trace ((indices es).map (·, 1)) (pending q) = stores es := by
  induction es generalizing q with
  | nil => exact drained h
  | cons event es ih =>
    obtain ⟨i,a⟩ := event
    obtain ⟨xs, atJob, more⟩ := next h
    have step := pop atJob
    cases a with
    | none =>
      change pending q = _ at step
      rw [step]
      exact ih more
    | some x =>
      change pull 1 i (pending q) = _ at step
      change trace ((i,1) :: (indices es).map (·, 1)) (pending q) = x :: stores es
      rw [trace, step]
      exact congrArg (List.cons x) (ih more)

theorem replay_indices {ws : List Stores} {es : List Event} (h : joined (jobs ws) es = true) :
    trace ((indices es).map (·, 1)) ws = stores es := by
  have same : pending (jobs ws) = ws := by
    clear h
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      change (w.map some ++ [none]).filterMap id :: pending (jobs ws) = _
      rw [ih, List.filterMap_append]
      have keep : (w.map some).filterMap id = w := by
        induction w with
        | nil => rfl
        | cons _ _ recEq => exact congrArg (List.cons _) recEq
      simp [keep]
  simpa only [same] using schedule h

theorem mixed {ws : List Stores} {es : List Event} (h : joined (jobs ws) es = true) :
    Mixed ws (stores es) := by
  rw [← replay_indices h]
  exact trace_mixed _ _

/-- Stores take effect as they occur. Completion does not modify the file. -/
def visible : ByteArray → List Event → ByteArray
  | b, [] => b
  | b, (_,none) :: es => visible b es
  | b, (_,some x) :: es => visible (store b x) es

theorem visible_eq (b : ByteArray) (es : List Event) :
    visible b es = write b (stores es) := by
  induction es generalizing b with
  | nil => rfl
  | cons event _ ih =>
    obtain ⟨i,a⟩ := event
    cases a with
    | none => exact ih b
    | some x => exact ih (store b x)

theorem final_file {ws : List Stores} {es : List Event} (h : joined (jobs ws) es = true)
    (b : ByteArray) (free : Apart ws) : visible b es = ws.foldl write b :=
  (visible_eq b es).trans (threads (mixed h) free b)

/-- The same log supplies both the barrier result and the plan in threads_iff. -/
theorem joined_threads (log : Nat → List Stores → List Event)
    (ok : ∀ n ws, joined (jobs ws) (log n ws) = true) :
    Threads (fun n ws => visible (zeros n) (log n ws)) := by
  apply (threads_iff _).mpr
  intro n ws
  exact ⟨(indices (log n ws)).map (·, 1), by
    rw [chunks, run_eq, replay_indices (ok n ws), visible_eq]⟩

/-- A concrete fallback schedule witnesses that the barrier can be reached
for every queue. Other jobs can still run first in any accepted log. -/
def ordered : Queue → List Event
  | [] => []
  | w :: q => w.map (0, ·) ++ (ordered q).map fun (i,a) => (i+1,a)

private theorem shift {q : Queue} {es : List Event} (h : joined q es = true) :
    joined ([] :: q) (es.map fun (i,a) => (i+1,a)) = true := by
  induction es generalizing q with
  | nil => exact h
  | cons event es ih =>
    obtain ⟨i,a⟩ := event
    obtain ⟨xs, atJob, more⟩ := next h
    simp [joined, atJob, ih more]

private theorem front (w : List Action) {q : Queue} {es : List Event}
    (h : joined ([] :: q) es = true) :
    joined (w :: q) (w.map (0, ·) ++ es) = true := by
  induction w with
  | nil => exact h
  | cons a w ih => simp [joined, ih]

theorem ordered_joined (q : Queue) : joined q (ordered q) = true := by
  induction q with
  | nil => rfl
  | cons w q ih => exact front w (shift ih)

theorem ordered_threads :
    Threads (fun n ws => visible (zeros n) (ordered (jobs ws))) :=
  joined_threads (fun _ ws => ordered (jobs ws)) fun _ _ => ordered_joined _

/-- The static call keeps the empty dynamic job at index 1. Inputs and
notes share index 0. Recover the stage order after the barrier. -/
theorem static_file (one : Content) (unwind tables headers : Stores) (b : ByteArray)
    {es : List Event}
    (h : joined (jobs [one.inputs ++ one.notes, [], unwind, tables, headers]) es = true)
    (free : Apart [one.inputs, [], unwind, one.notes, tables, headers]) :
    visible b es =
      write (write (write (write (write b one.inputs) unwind) one.notes) tables) headers := by
  rw [final_file h b (together free)]
  simp only [List.foldl_cons, List.foldl_nil, write_append]
  simp only [Apart, List.pairwise_cons] at free
  change write (write (write (write (write b one.inputs) one.notes) unwind) tables) headers = _
  rw [write_comm (xs := unwind) (ys := one.notes) (free.2.2.1 _ (by simp))]

end DriverJobJoin
