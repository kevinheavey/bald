import DriverLayoutExitMir
import DriverExitPair
import DriverProductionObserveCalls

/-! Factor the checked continuation on the positive GNU path. The two
cuts are resolution::run returning to finish_link_expanded and the layout
phase timer after RequiredSymbols::finish. The latter continuation includes
the remaining diagnostics and the actual writer. No assumption that it
returns bytes, that layout succeeds, or that a retry would fail.

This is a control projection. Connecting the reached call arguments and
their results to one native execution remains necessary. In particular
the path must start at the resolution return for this diagnosis, the
incremental field must reflect the command, and L must carry the state
needed by the continuation. The MIR check does not prove these data facts. -/
namespace LinkReference.Equivalence.DriverLayoutExit
open DriverProductionObserve (Sites Gates)
open DriverFreshExits (State argv incremental request)
open DriverExitPair (Pins dropPatchRoom enabled)
open DriverRouteEvidence.Witness (j1)

variable {T : LinkRoutes.Types} {ε G P R D L : Type}

/-- The result of the first compute call is the raw layout site.
The second call is a separate observation with no pre_core. -/
structure Calls (ε D L : Type) where
  path : D → Path ε .resolution
  pins : D → Pins
  otherFormat : D → Bool
  initial : D → Except ε L
  retry : D → Except ε L
  checks : L → Checks ε
  after : L → Except ε ByteArray

variable (s : State) (c : Calls ε D L) (r : Sites T ε G P R D L)

noncomputable def dropAt (d : D) :=
  dropPatchRoom (enabled (incremental j1 (request argv) s.eligible)
    j1.finish.relocatable (c.otherFormat d)) (c.pins d)

/-- Keep early exits on the layout side and the two following checks
on the emit side. Neither observation calls the projected driver. -/
def layout (d : D) : Except ε L :=
  match (c.path d).failure with
  | some e => .error e
  | none => c.initial d

def emit (l : L) := (c.checks l).resume (c.after l)

noncomputable def caller (d : D) :=
  (c.path d).run (dropAt s c d) (c.initial d) (c.retry d) c.checks c.after

noncomputable def project : Sites T ε G P R D L :=
  {r with checked := caller s c, layout := layout c, emit := emit c}

/-- The output-kind projection used at the switch after the options join. -/
theorem executable : j1.finish.relocatable = false :=
  (DriverRouteFresh.options DriverExitPair.hands).2.2.1

variable (a : s.cache ≠ some "a.o") (b : s.cache ≠ some "b.o")
include a b

/-- Exactly the checked field of Output. Even on an initial error the
retry result is unconstrained. -/
theorem checked (d : D) :
    let u := project s c r
    u.checked d = (u.layout d).bind u.emit := by
  have off : dropAt s c d = false :=
    DriverExitPair.noDrop (DriverExitPair.exits s a b).1 _ _
  change caller s c d = (layout c d).bind (emit c)
  rw [caller,Path.reduce,off,layout]
  cases (c.path d).failure with
  | some => rfl
  | none => cases c.initial d <;> rfl

/-- Use an existing set of sites without replacing any field. Gates
supplies the connection back to the same successful diagnosis. The
remaining caller observation is a path through the individual Try sites,
and only a reached layout requires evidence about the emit continuation. -/
theorem fromFinish {t : LinkRoutes.Calls T} {x us}
    {p : DriverProductionObserve.Prepared t x us} {pop : P} {v : R} {d : D}
    (g : Gates r pop p) (bound : r.bind pop = .ok v) (diag : r.diagnose pop v = .ok d)
    (observed : r.finish pop = caller s c d)
    (first : r.layout d = layout c d)
    (last : ∀ l, layout c d = .ok l → r.emit l = emit c l) :
    r.checked d = (r.layout d).bind r.emit := by
  have reached : r.finish pop = r.checked d := by
    rw [g.finish,bound]
    change r.bound pop v = _
    rw [g.bound v bound,diag]; rfl
  have eq : caller s c d = (layout c d).bind (emit c) := checked s c r a b d
  rw [← reached,observed,eq,first]
  cases h : layout c d with
  | error => rfl
  | ok l => exact (last l h).symm

/-- For narrower sites consisting of compute alone and the tail after
the phase checks, discharge the two cut equations by local successes. -/
theorem raw (d : D) (passed : (c.path d).failure = none)
    (valid : ∀ l, c.initial d = .ok l →
      (c.checks l).debug = .ok () ∧ (c.checks l).required = .ok ()) :
    caller s c d = (c.initial d).bind c.after := by
  rw [caller,Path.reduce,passed,show dropAt s c d = false from
    DriverExitPair.noDrop (DriverExitPair.exits s a b).1 _ _]
  cases h : c.initial d with
  | error => rfl
  | ok l =>
    change (c.checks l).resume (c.after l) = _
    rw [Checks.resume,(valid l h).1,(valid l h).2]; rfl

/-- Keep the original layout and emit sites on the ordinary route.
Only the checked caller is installed. A failed first layout imposes
no obligations at either following check. -/
noncomputable def install (before : D → Ordinary ε) (pins : D → Pins) (format : D → Bool)
    (retry : D → Except ε L) (checks : L → Checks ε) : Sites T ε G P R D L :=
  {r with checked := caller s ⟨fun d => (before d).path,pins,format,r.layout,retry,checks,r.emit⟩}

theorem ordinary (before : D → Ordinary ε) (pins : D → Pins) (format : D → Bool)
    (retry : D → Except ε L) (checks : L → Checks ε) (d : D)
    (resolved : (before d).resolution = .ok ())
    (policy : (before d).policy = .ok ())
    (deps : (before d).dependencies.getD (.ok ()) = .ok ())
    (post : (before d).apply = .ok ())
    (sparse : (before d).sparse.getD (.ok ()) = .ok ())
    (valid : ∀ l, r.layout d = .ok l →
      (checks l).debug = .ok () ∧ (checks l).required = .ok ()) :
    let u := install s r before pins format retry checks
    u.checked d = (u.layout d).bind u.emit := by
  refine raw s ⟨fun d => (before d).path,pins,format,r.layout,retry,checks,r.emit⟩ a b d ?_ valid
  change (before d).path.failure = none
  rw [Ordinary.failure,resolved,policy,deps,post,sparse]
  rfl

#print axioms ordinary
#print axioms checked
#print axioms fromFinish
#print axioms raw
end LinkReference.Equivalence.DriverLayoutExit
