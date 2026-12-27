import DriverWriterReplays

/-! Audit the return tokens erased by dispatch. The barrier checks every
job's local history, whereas replay alone checks only the store stream. -/
namespace DriverAuditWriter
open LinkRoutes DriverJobJoin DriverWriterReplays

/-- Exact barrier criterion, including stray events outside the queue. -/
theorem joined_iff {q : Queue} {es : List Event} :
    joined q es = true ↔ ∀ i : Nat, history i es = q[i]?.getD [] := by
  refine ⟨history_eq, ?_⟩
  induction es generalizing q with
  | nil =>
    intro h
    apply List.all_eq_true.mpr
    intro xs mem
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
    have e := h i
    simp [history, hi] at e
    simp [← e]
  | cons event es ih =>
    obtain ⟨i,a⟩ := event
    intro h
    have head : a :: history i es = q[i]?.getD [] := by
      simpa [history] using h i
    cases atJob : q[i]? with
    | none => simp [atJob] at head
    | some xs =>
      have eq : xs = a :: history i es := by simpa [atJob] using head.symm
      subst xs
      have more : joined (q.set i (history i es)) es = true := by
        apply ih
        intro j
        by_cases same : j = i
        · subst j
          obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp atJob
          simp [bound]
        · simpa [history, List.getElem?_set, same, Ne.symm same] using h j
      simp [joined, atJob, more]

/-- Insert job zero into a log for the remaining jobs, preserving the
requested store order and every old history (with its index shifted). -/
private def Lifted (w : Stores) (es : List Event) (all : Stores) : Prop :=
  ∃ out, stores out = all ∧ history 0 out = w.map some ++ [none] ∧
    ∀ i : Nat, history (i+1) out = history i es

private theorem left {w all : Stores} {es : List Event} (x : Nat × UInt8)
    (h : Lifted w es all) : Lifted (x :: w) es (x :: all) := by
  obtain ⟨out,rfl,zero,rest⟩ := h
  refine ⟨(0,some x) :: out, rfl, ?_, ?_⟩
  · exact congrArg (List.cons (some x)) zero
  · intro i
    simpa [history] using rest i

private theorem right {w all : Stores} {es : List Event} (j : Nat) (a : Action)
    (h : Lifted w es all) :
    Lifted w ((j,a) :: es) (a.toList ++ all) := by
  obtain ⟨out,rfl,zero,rest⟩ := h
  refine ⟨(j+1,a) :: out, by cases a <;> rfl, ?_, ?_⟩
  · simpa [history] using zero
  · intro i
    by_cases eq : i = j
    · subst j
      simpa [history] using congrArg (List.cons a) (rest i)
    · simpa [history, eq] using rest i

private theorem lift_log {w all : Stores} {es : List Event}
    (step : LinkSchedule.Interleave w (stores es) all) : Lifted w es all := by
  induction es generalizing w all with
  | nil =>
    change LinkSchedule.Interleave w [] all at step
    induction w generalizing all with
    | nil =>
      cases step
      exact ⟨[(0,none)], rfl, rfl, fun i => by simp [history]⟩
    | cons x xs ih =>
      cases step with
      | left more => exact left x (ih more)
  | cons event es ih =>
    obtain ⟨j,a⟩ := event
    cases a with
    | none => exact right j none (ih step)
    | some y =>
      change LinkSchedule.Interleave w (y :: stores es) all at step
      induction w generalizing all with
      | nil =>
        cases step with
        | right more => exact right j (some y) (ih more)
      | cons x xs recEq =>
        cases step with
        | left more => exact left x (recEq more)
        | right more => exact right j (some y) (ih more)

/-- The barrier realizes exactly the interleavings in the claim. This
quantifies over possible logs, not the validity of a given observed log. -/
theorem mixed_iff_joined {ws : List Stores} {all : Stores} :
    Mixed ws all ↔ ∃ es, joined (jobs ws) es = true ∧ stores es = all := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], rfl, rfl⟩
    | @cons w ws rest all tail step ih =>
      obtain ⟨es,ok,rfl⟩ := ih
      obtain ⟨out,eq,zero,more⟩ := lift_log step
      refine ⟨out, joined_iff.mpr ?_, eq⟩
      rintro (_ | i)
      · exact zero
      · exact (more i).trans (history_eq ok i)
  · rintro ⟨es,ok,rfl⟩
    exact mixed ok

/-- At the driver boundary the same mix admits a completed log for
each invocation. This does not recover the runtime's actual events. -/
theorem threads_iff_joined (mix : Nat → List Stores → ByteArray) :
    Threads mix ↔ ∀ n ws, ∃ es, joined (jobs ws) es = true ∧
      mix n ws = visible (zeros n) es := by
  constructor
  · intro h n ws
    obtain ⟨all,valid,eq⟩ := h n ws
    obtain ⟨es,ok,rfl⟩ := mixed_iff_joined.mp valid
    exact ⟨es,ok,eq.trans (visible_eq _ _).symm⟩
  · intro h n ws
    obtain ⟨es,ok,eq⟩ := h n ws
    exact ⟨stores es,mixed ok,eq.trans (visible_eq _ _)⟩

/-- Execution places no extra constraint on return tokens. -/
theorem execution_iff {n : Nat} {ws : List Stores} {es : List Event} {initial : ByteArray} :
    Execution n ws es initial ↔ initial = zeros n ∧
      DriverThreads.trace (dispatch es) ws = stores es := by
  refine ⟨fun e => ⟨e.fresh, e.trace⟩, ?_⟩
  rintro ⟨fresh, trace⟩
  subst initial
  refine ⟨rfl, trace, ?_, visible_eq _ _, ?_⟩
  · rw [← trace]
    exact DriverThreads.trace_mixed _ _
  · rw [DriverThreads.chunks, DriverThreads.run_eq, trace, visible_eq]

/-- Repeating an idempotent store can leave every byte unchanged.
Count occurrences before projecting to the file. -/
theorem mixed_length {ws : List Stores} {all : Stores} (m : Mixed ws all) :
    all.length = ws.flatten.length := by
  have count {xs ys zs : Stores} (h : LinkSchedule.Interleave xs ys zs) :
      zs.length = xs.length + ys.length := by
    induction h <;> simp only [List.length_cons, List.length_nil] <;> omega
  induction m with
  | nil => rfl
  | cons _ step ih => rw [count step, ih, List.flatten_cons, List.length_append]

/-- Bad output for any initial file forces failure of at least one of the
two independent conditions. A rejected log may still give good bytes. -/
theorem bad_output {ws : List Stores} {es : List Event} {b : ByteArray}
    (bad : visible b es ≠ ws.foldl write b) :
    (¬ Apart ws) ∨ ((¬ Mixed ws (stores es)) ∧ joined (jobs ws) es = false) := by
  by_cases free : Apart ws
  · have unmixed : ¬ Mixed ws (stores es) :=
      fun m => bad ((visible_eq b es).trans (threads m free b))
    exact .inr ⟨unmixed, Bool.eq_false_iff.mpr fun h => unmixed (mixed h)⟩
  · exact .inl free

#print axioms joined_iff
#print axioms mixed_iff_joined
#print axioms threads_iff_joined
#print axioms execution_iff
#print axioms mixed_length
#print axioms bad_output
end DriverAuditWriter
