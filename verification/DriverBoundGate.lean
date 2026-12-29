import DriverBoundGateGraph
import DriverProductionObserveCalls

/-! Post-bind sequencing for the ordinary resolution caller. The
diagnostic site includes the pre-call preparation. On the reached
success arm, numeric assignments, the shared warning call and packing
are the start of checked. Keep the post-diagnostic state opaque, so
checked can observe the mutable return and can itself fail.

The text MIR check covers normal edges from bb267, with before_gc and
script_layout absent. It supplies neither termination nor the foreign
call, alias and drop contracts. Matching the native site projections to
the particular execution and proving the other Gates remain separate. -/
namespace LinkReference.Equivalence.DriverBoundGate
open DriverProductionObserve LinkRoutes

variable {ε D : Type}

/-- The intermediate error local is distinct from the outgoing result.
Only the final pack can invoke the successful continuation. -/
inductive Slot (ε D : Type) where
  | start
  | result (v : Except ε D)
  | localError (e : ε)
  | mutableLoan (d : D)
  | sharedLoan (d : D)
  | returned (out : Except ε ByteArray)

def step (call : Except ε D) (checked : D → Except ε ByteArray) :
    Slot ε D → Op → Option (Slot ε D)
  | .start, .diagnose => some (.result call)
  | .result (.error e), .take => some (.localError e)
  | .localError e, .wrap => some (.returned (.error e))
  | .result (.ok d), .numeric => some (.mutableLoan d)
  | .mutableLoan d, .warn => some (.sharedLoan d)
  | .sharedLoan d, .pack => some (.returned (checked d))
  | _, _ => none

def replay (call : Except ε D) (checked : D → Except ε ByteArray) (w : List Op) :
    Option (Except ε ByteArray) := do
  let .returned value ← w.foldlM (step call checked) .start | none
  return value

def failed : Except ε D → Bool
  | .ok _ => false
  | .error _ => true

theorem sequence (call : Except ε D) (checked : D → Except ε ByteArray)
    {w} (path : Returns (graph (failed call)) 267 w) :
    replay call checked w = some (call.bind checked) := by
  rw [exactWord (certified _) path]
  cases call <;> rfl

def sampleWord (bad : Bool) := (267 :: path bad).flatMap events

theorem sample (bad : Bool) : Returns (graph bad) 267 (sampleWord bad) := by
  have eq : sampleWord bad = labels bad 267 := by cases bad <;> decide +kernel
  rw [eq]
  exact reachable bad

/-- This projection is executable without a witness for which warning
loops ran. Every normally returning trace agrees with it. -/
def project (call : Except ε D) (checked : D → Except ε ByteArray) : Except ε ByteArray :=
  (replay call checked (sampleWord (failed call))).get (by
    rw [sequence call checked (sample _)]
    rfl)

theorem projection (call : Except ε D) (checked : D → Except ε ByteArray) :
    project call checked = call.bind checked := by
  exact Option.some.inj ((Option.some_get _).trans (sequence call checked (sample _)))

variable {T : Types} {G P R L : Type} {r : Sites T ε G P R D L} {pop : P}

/-- Install only the continuation under test. No decision uses a
particular disk, binding, error or output. -/
def install (r : Sites T ε G P R D L) : Sites T ε G P R D L :=
  { r with bound := fun q b => project (r.diagnose q b) r.checked }

/-- The choice of path in project cannot change a normal return. -/
theorem agrees {a : R} {w}
    (run : Returns (graph (failed (r.diagnose pop a))) 267 w) :
    replay (r.diagnose pop a) r.checked w = some ((install r).bound pop a) := by
  exact (sequence _ _ run).trans (congrArg some (projection _ _).symm)

theorem bound (r : Sites T ε G P R D L) (pop : P) :
    ∀ a, (install r).bind pop = .ok a →
      (install r).bound pop a = ((install r).diagnose pop a).bind (install r).checked := by
  intro a _
  exact projection _ _

/-- Supply the remaining fields of DriverScopeJoin.Execution.gates
for this one successful bind. No quantification over unreachable
resolutions, and no successful diagnosis or layout premise. -/
theorem gates {c : Calls T} {x : T.Settings} {us : List T.Object}
    {p : Prepared c x us} {a : R} (ok : r.bind pop = .ok a)
    (globals : r.globals pop = .ok p.shards)
    (comdat : r.comdat pop = .ok p.dropped)
    (winners : r.winners pop = p.winners)
    (classify : r.classify pop = .ok p.classes)
    (kept : r.kept a = c.kept p.dropped)
    (finish : r.finish pop = (r.bind pop).bind ((install r).bound pop))
    (bind : c.bind x us p.dropped p.winners = some (r.binding a))
    (diagnose : c.undefined x us (r.binding a) (c.kept p.dropped) =
      (r.diagnose pop a).toOption.map (fun _ => ())) :
    Gates (install r) pop p := by
  refine ⟨globals,comdat,winners,classify,?_,finish,?_,bound r pop,?_⟩
  · intro b hb
    cases Except.ok.inj (ok.symm.trans hb)
    exact kept
  · change _ = (r.bind pop).toOption.map r.binding
    rw [bind,ok]; rfl
  · intro b hb
    cases Except.ok.inj (ok.symm.trans hb)
    exact diagnose

#print axioms sequence
#print axioms projection
#print axioms bound
#print axioms agrees
#print axioms gates
end LinkReference.Equivalence.DriverBoundGate
