import LinkDispatchMir

/-!
Normal return traces from the ELF driver's MIR. A missing result means
the full link must be tried. Some(Err) must pass the error to the caller.
Recovery and discard events denote calls, without assumptions about the
bytes left on disk. Pool setup can fail before the fast check is reached.
-/
namespace LinkDispatch

inductive Verdict where
  | full | nullOk | nullMissing | nullError | patchOk | patchError

inductive Attempt where
  | absent | ok | err

inductive MapResult where
  | absent | missing | replayFailed | replayed

/-- Select traces by input discriminants and opaque service answers.
For patches the answer is the Result of patch.and_then(publish). -/
def modeMatch : Verdict → Trace → Bool
  | .full, .full :: _ => true
  | .nullOk, .nullLink :: _ :: .ok :: _ => true
  | .nullMissing, .nullLink :: _ :: .err :: .missing :: _ => true
  | .nullError, .nullLink :: _ :: .err :: .other :: _ => true
  | .patchOk, .patchLink :: xs => xs.contains .ok
  | .patchError, .patchLink :: xs => xs.contains .err
  | _, _ => false

def modeTrace : Verdict → Trace
  | .full => [.full, .decline]
  | .nullOk => [.nullLink, .commitNull, .ok, .success]
  | .nullMissing => [.nullLink, .commitNull, .err, .missing, .decline]
  | .nullError => [.nullLink, .commitNull, .err, .other, .failure]
  | .patchOk => [.patchLink, .patch, .publishOnOk, .ok, .commitPatch, .success]
  | .patchError => [.patchLink, .patch, .publishOnOk, .discard, .err, .decline]

theorem mode_exact (v : Verdict) :
    Mir.publish = [[.publish, .mapDirty]] ∧
    Mir.mode.filter (modeMatch v) = [modeTrace v] := by
  cases v <;> decide

def mapMatch : MapResult → Trace → Bool
  | .absent, .noMap :: _ => true
  | .missing, .mapFile :: _ :: .err :: _ => true
  | .replayFailed, .mapFile :: _ :: .ok :: _ :: .err :: _ => true
  | .replayed, .mapFile :: _ :: .ok :: _ :: .ok :: _ => true
  | _, _ => false

def mapTrace : MapResult → Trace
  | .absent => [.noMap, .success]
  | .missing => [.mapFile, .requireMap, .err, .failure]
  | .replayFailed => [.mapFile, .requireMap, .ok, .replay, .err, .failure]
  | .replayed => [.mapFile, .requireMap, .ok, .replay, .ok, .success]

theorem map_exact (m : MapResult) :
    Mir.post.filter (mapMatch m) = [mapTrace m] := by
  cases m <;> decide

def matchesAttempts : Attempt → Attempt → Trace → Bool
  | .ok, _, .hasLazy :: _ :: .ok :: _ => true
  | .err, _, .hasLazy :: _ :: .err :: _ => true
  | .absent, .ok, .noLazy :: .hasReplace :: _ :: .ok :: _ => true
  | .absent, .err, .noLazy :: .hasReplace :: _ :: .err :: _ => true
  | .absent, .absent, .noLazy :: .noReplace :: _ => true
  | _, _, _ => false

def completeMatch (l r : Attempt) (declined : Bool) (w : Trace) : Bool :=
  matchesAttempts l r w && (!(w.contains .mode) || w.contains (if declined then .none else .some))

def completeTrace (l r : Attempt) (declined : Bool) : Trace :=
  let rest : Trace := if declined then [.mode, .none, .recover, .decline]
                      else [.mode, .some, .andThen, .propagate]
  match l, r with
  | .ok, _ => [.hasLazy, .lazy, .ok, .success]
  | .err, _ => [.hasLazy, .lazy, .err, .discard, .recover, .decline]
  | .absent, .ok => [.noLazy, .hasReplace, .replace, .ok, .success]
  | .absent, .err => .noLazy :: .hasReplace :: .replace :: .err :: rest
  | .absent, .absent => .noLazy :: .noReplace :: rest

theorem complete_exact (l r : Attempt) (d : Bool) :
    Mir.complete.filter (completeMatch l r d) = [completeTrace l r d] := by
  cases l <;> cases r <;> cases d <;> decide

/-- Filtering by service outcomes discards no unclassified paths. -/
theorem covered :
    (∀ w ∈ Mir.mode, ∃ v ∈ [Verdict.full, .nullOk, .nullMissing, .nullError, .patchOk, .patchError],
      modeMatch v w = true) ∧
    (∀ w ∈ Mir.post, ∃ m ∈ [MapResult.absent, .missing, .replayFailed, .replayed],
      mapMatch m w = true) ∧
    (∀ w ∈ Mir.complete, ∃ l ∈ [Attempt.absent, .ok, .err],
      ∃ r ∈ [Attempt.absent, .ok, .err], ∃ d : Bool, completeMatch l r d w = true) := by
  decide

/-- Compose the extracted traces. Only Some(Ok) runs the map closure.
Some(Err) bypasses that closure by the Result::and_then contract. -/
def run (l r : Attempt) (v : Verdict) (m : MapResult) : List (Option Event) :=
  (Mir.mode.filter (modeMatch v)).flatMap fun ordinary =>
    (Mir.complete.filter (completeMatch l r (ordinary.getLast? == some .decline))).flatMap fun outer =>
      if outer.getLast? == some .propagate then
        if ordinary.getLast? == some .success then
          (Mir.post.filter (mapMatch m)).map List.getLast?
        else [ordinary.getLast?]
      else [outer.getLast?]

def policy (l r : Attempt) (v : Verdict) (m : MapResult) : Event :=
  match l, r with
  | .ok, _ | .absent, .ok => .success
  | .err, _ => .decline
  | .absent, _ =>
    match v with
    | .full | .nullMissing | .patchError => .decline
    | .nullError => .failure
    | .nullOk | .patchOk =>
      match m with
      | .absent | .replayed => .success
      | .missing | .replayFailed => .failure

theorem fast_result (l r : Attempt) (v : Verdict) (m : MapResult) :
    run l r v m = [some (policy l r v m)] := by
  simp only [run, (mode_exact v).2, complete_exact, map_exact,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  cases l <;> cases r <;> cases v <;> cases m <;> decide

namespace Overlap

/-- Inline the scope body at the call, leaving the worker unordered
relative to the run. Only the normal return of the scope is observed. -/
def inlined : List Row :=
  route.flatMap fun w =>
    if .scoped ∈ w then scope.map fun inner => w.flatMap fun e =>
      if e = .scoped then inner else [e]
    else [w]

/-- The caller always runs prepare/finish once. An error returned by
the scope triggers validation. Only a validation error replaces it.
A worker failure by itself never introduces a second run. -/
theorem run_once :
    (∀ w ∈ inlined, w.count .run = 1 ∧
      (.validate ∈ w ↔ w.take 4 = [.nonempty, .spawn, .run, .err]) ∧
      (.overrideError ∈ w ↔ w.take 6 = [.nonempty, .spawn, .run, .err, .validate, .err])) ∧
    (∀ w ∈ worker ++ decode, .run ∉ w) := by decide

/-- Retain only the calls observed by the dispatch model. -/
def calls : List Row := (inlined.map (·.filter (· == .run))).eraseDups

theorem calls_exact : calls = [[.run]] := by decide

end Overlap

-- Inline calls according to the FastRelinkCheck passed at each call site.
private def inlineStage : Trace → List Trace
  | [.bootstrap, .twoStage] => Mir.bootstrap
  | [.precreated, .twoStage] => Mir.precreated
  | [.fast, .none, .completed] => Mir.completed.map (.fast :: .none :: ·)
  | [.fast, .none, .singleStage] => Mir.full.map (.fast :: .none :: ·)
  | w => [w]

private def inlineExpanded (w : Trace) : List Trace :=
  if w.getLast? == some .expanded then
    Overlap.calls.flatMap fun calls => calls.flatMap fun _ => Mir.expanded.map (w.dropLast ++ ·)
  else [w]

def driver := (Mir.inner.flatMap inlineStage).flatMap inlineExpanded

def fallback : List Trace :=
  [[.fast, .none, .failure],
   [.fast, .none, .expand, .failure],
   [.fast, .none, .expand, .scripts, .failure],
   [.fast, .none, .expand, .scripts, .implied, .failure],
   [.fast, .none, .expand, .scripts, .implied, .prepare, .err, .failure],
   [.fast, .none, .expand, .scripts, .implied, .prepare, .ok, .finish, .locate]]

/-- Bound the normal shapes after inlining both full-link pool strategies.
Failure while preparing pools may precede a probe. Only a decline leads
to expansion. Every Some result is returned directly, including errors. -/
theorem driver_routes :
    Mir.outer = [[.inner, .classify, .propagate]] ∧ Mir.fast = [[.cached, .complete]] ∧
    ∀ t ∈ driver, t = [.failure] ∨ t = [.fast, .some, .propagate] ∨
      t ∈ fallback := by
  decide

/-- Connect the probe's Option discriminator to the branch in the caller.
Some includes errors. A pool setup failure can precede this test. -/
def follows (answer : Event) : Trace → Prop
  | .fast :: .some :: _ => answer ≠ .decline
  | .fast :: .none :: _ => answer = .decline
  | _ => True

/-- For every combination of service results, the only expansion edges
are reached on a decline. A probe error returns through the same
propagation edge as a success and cannot reach a second probe. -/
theorem dispatch {l r : Attempt} {v : Verdict} {m : MapResult} {answer : Event}
    {path : Trace} (p : path ∈ driver)
    (result : some answer ∈ run l r v m) (handoff : follows answer path) :
    answer = policy l r v m ∧
    (path = [.failure] ∨
     (answer ≠ .decline ∧ path = [.fast, .some, .propagate]) ∨
     (answer = .decline ∧ path ∈ fallback)) := by
  rw [fast_result] at result
  refine ⟨Option.some.inj (List.mem_singleton.mp result), ?_⟩
  rcases driver_routes.2.2 path p with before | fast | full
  · exact .inl before
  · subst path
    exact .inr (.inl ⟨handoff,rfl⟩)
  · have start : ∀ t ∈ fallback, ∃ tail, t = .fast :: .none :: tail := by
      simp [fallback]
    obtain ⟨tail,rfl⟩ := start path full
    exact .inr (.inr ⟨handoff,full⟩)

end LinkDispatch
