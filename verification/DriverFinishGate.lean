import DriverProductionObserveCalls

/-! Normal returns of finish_link_expanded on the direct GNU WithoutGc
arm. DriverFinishGateCheck follows the three nested question marks in
rustc MIR. This is a projection, not a semantics of rustc. Drops return
normally, From<anyhow::Error> for anyhow::Error is identity, and the
callbacks close over the same request and population.

The cut for Sites.bind is the *return of the FnMut*, not its inner
resolve_finish call. In particular default_bounds, apply_common_provides
and install are inside that cut. Leave everything starting with the
returned resolution and None marking to the owner of Sites.bound. -/
namespace LinkReference.Equivalence.DriverFinishGate
open LinkRoutes (Types Calls)
open DriverProductionObserve (Sites Gates Prepared)

variable {T : Types} {ε G P R D L O A : Type}

/-- The two successors of Try::branch. A Break carries the residual,
not a value of the successful result type. -/
inductive Flow (ε A : Type) where
  | next (a : A)
  | stop (error : ε)

def branch : Except ε A → Flow ε A
  | .ok a => .next a
  | .error e => .stop e

/-- No EH header, LTO, archive exclusion, DSO, wrapping or script.
Keep the three writes, without assuming any is an identity. -/
def closure (resolve : Except ε R) (bounds provides install : R → R) : Except ε R :=
  match branch resolve with
  | .stop e => .error e
  | .next a => .ok (install (provides (bounds a)))

/-- O is the successful ResolutionOutput, including the returned
pre_core. The two callbacks are the rest of resolution::run and the
rest of finish_link_expanded. They may independently fail. The outer
Ok(()) is observed with the in-memory bytes, as in Sites. This supplies
no publication or filesystem guarantee. -/
structure Tail (ε R O : Type) where
  resume : R → Except ε O
  complete : O → Except ε ByteArray

inductive Event where
  | callMut | runResidual | noMarking | finishResidual | unpack
  deriving DecidableEq, Repr

abbrev Trace (ε A : Type) := List Event × Except ε A

def run (value : Except ε R) (k : Tail ε R O) : Trace ε O :=
  match branch value with
  | .stop e => ([.callMut,.runResidual],.error e)
  | .next a => ([.callMut,.noMarking],k.resume a)

def outer (k : Tail ε R O) (ret : Trace ε O) : Trace ε ByteArray :=
  match branch ret.2 with
  | .stop e => (ret.1 ++ [.finishResidual],.error e)
  | .next o => (ret.1 ++ [.unpack],k.complete o)

theorem stopped (e : ε) (bounds provides install : R → R) (k : Tail ε R O) :
    outer k (run (closure (.error e) bounds provides install) k) =
      ([.callMut,.runResidual,.finishResidual],.error e) := rfl

theorem resumed (a : R) (k : Tail ε R O) :
    (outer k (run (.ok a) k)).2 = (k.resume a).bind k.complete := by
  simp only [outer,run,branch]
  cases k.resume a <;> rfl

/-- Status before dedup_comdats and between the joined results and
resolution::run (including build_link_options). On this specialization
discard_sections is empty and gc_prepass returns Disabled. The other
fork returns WithoutGc(mid), so only pre_core can fail in that join.
The resolution and pre-layout types may retain additional native data. -/
structure Leaves (T : Types) (ε P R O : Type) where
  before : P → Except ε Unit
  options : P → T.Dropped → T.Shards → Except ε Unit
  /-- Remaining right-fork status after classify_all, including bin_core
  when enabled. Its returned data are captured in tail. -/
  preCore : P → T.Classes → Except ε Unit
  tail : P → T.Winners → T.Classes → Tail ε R O

variable (r : Sites T ε G P R D L) (l : Leaves T ε P R O)

/-- Joint results are inspected in caller order, irrespective of worker
completion order. The trace starts at the call_mut site. -/
def execute (pop : P) : Trace ε ByteArray :=
  match branch (l.before pop) with
  | .stop e => ([],.error e)
  | .next () =>
    match branch (r.comdat pop), branch (r.globals pop) with
    | .stop e, _ | .next _, .stop e => ([],.error e)
    | .next d, .next s =>
      match branch (l.options pop d s) with
      | .stop e => ([],.error e)
      | .next () =>
        match branch (r.classify pop) with
        | .stop e => ([.finishResidual],.error e)
        | .next pre =>
          match branch (l.preCore pop pre) with
          | .stop e => ([.finishResidual],.error e)
          | .next () =>
            let k := l.tail pop (r.winners pop) pre
            outer k (run (r.bind pop) k)

/-- Replace only the finish site. In particular bind, bound, diagnose
and checked are the original operations, even off the reached path. -/
def project : Sites T ε G P R D L :=
  {r with finish := fun pop => (execute r l pop).2}

variable {r l} {c : Calls T} {x : T.Settings} {us : List T.Object} {pop : P}
  {p : Prepared c x us}

structure Ready (r : Sites T ε G P R D L) (l : Leaves T ε P R O) (pop : P)
    (p : Prepared c x us) : Prop where
  before : l.before pop = .ok ()
  comdat : r.comdat pop = .ok p.dropped
  globals : r.globals pop = .ok p.shards
  options : l.options pop p.dropped p.shards = .ok ()
  winners : r.winners pop = p.winners
  classify : r.classify pop = .ok p.classes
  preCore : l.preCore pop p.classes = .ok ()

theorem reached (h : Ready r l pop p) :
    execute r l pop =
      let k := l.tail pop p.winners p.classes
      outer k (run (r.bind pop) k) := by
  unfold execute
  rw [h.before,h.comdat,h.globals]
  simp only [branch,h.options,h.classify,h.preCore,h.winners]

/-- No equation about bound, diagnosis or the writer, even for a binding
whose continuation would return the same payload. -/
theorem shortCircuit (h : Ready r l pop p) {e} (bad : r.bind pop = .error e) :
    execute r l pop = ([.callMut,.runResidual,.finishResidual],.error e) := by
  rw [reached h,bad]
  rfl

/-- The only continuation fact needed is local to the actual returned
resolution. Neither the resolution tail nor the outer tail need succeed. -/
def Split (r : Sites T ε G P R D L) (pop : P) (k : Tail ε R O) : Prop :=
  ∀ a, r.bind pop = .ok a → r.bound pop a = (k.resume a).bind k.complete

theorem finish (h : Ready r l pop p) (cut : Split r pop (l.tail pop p.winners p.classes)) :
    (project r l).finish pop = (r.bind pop).bind (r.bound pop) := by
  change (execute r l pop).2 = _
  rw [reached h]
  cases ret : r.bind pop with
  | error => rfl
  | ok a => exact (resumed a _).trans (cut a ret).symm

/-- Assemble exactly the Gates consumed by DriverScopeJoin.Execution.
Specialize T to (DriverProductionRoot.between T).types and c to calls f t.
No new obligations on the error branch, including for kept. -/
theorem gates (h : Ready r l pop p) (cut : Split r pop (l.tail pop p.winners p.classes))
    (kept : ∀ a, r.bind pop = .ok a → r.kept a = c.kept p.dropped)
    (binding : c.bind x us p.dropped p.winners = (r.bind pop).toOption.map r.binding)
    (bound : ∀ a, r.bind pop = .ok a → r.bound pop a = (r.diagnose pop a).bind r.checked)
    (diagnose : ∀ a, r.bind pop = .ok a →
      c.undefined x us (r.binding a) (c.kept p.dropped) =
        (r.diagnose pop a).toOption.map (fun _ => ())) :
    Gates (project r l) pop p :=
  ⟨h.globals,h.comdat,h.winners,h.classify,kept,finish h cut,binding,bound,diagnose⟩

/-- The repeated-provider route needs neither a split of the successful
continuation nor any facts about the diagnostic site. -/
theorem clash (h : Ready r l pop p)
    (binding : c.bind x us p.dropped p.winners = (r.bind pop).toOption.map r.binding)
    (bad : c.bind x us p.dropped p.winners = none) :
    Gates (project r l) pop p ∧ ∃ e, r.bind pop = .error e ∧
      execute r l pop = ([.callMut,.runResidual,.finishResidual],.error e) := by
  cases ret : r.bind pop with
  | ok a => rw [bad,ret] at binding; cases binding
  | error e =>
    have absurd (a : R) (ok : r.bind pop = .ok a) : False := by rw [ret] at ok; cases ok
    exact ⟨gates h (fun a ok => (absurd a ok).elim) (fun a ok => (absurd a ok).elim)
      binding (fun a ok => (absurd a ok).elim) (fun a ok => (absurd a ok).elim),
      e,rfl,shortCircuit h ret⟩

/-- Observations of the closure at the very mid returned by resolve_mid.
All other captures are in pop. The post-call operations can mutate the
resolution. The raw binder need not return successfully. -/
structure Resolver (T : Types) (ε P R : Type) where
  resolve : P → T.Winners → Except ε R
  bounds : P → R → R
  provides : P → R → R
  install : P → R → R

variable (r l) (b : Resolver T ε P R)

/-- Read the saved pre_core result at the join. On a failed pre_core
there is no bound site. This is an observation of the same returned
value as in execute, not another classification. No diagnosis logic is
installed here. For an already projected bound use project and Split. -/
def sites : Sites T ε G P R D L :=
  {r with
    bind := fun z => closure (b.resolve z (r.winners z)) (b.bounds z) (b.provides z) (b.install z)
    bound := fun z a =>
      match r.classify z with
      | .error e => .error e
      | .ok pre =>
        let k := l.tail z (r.winners z) pre
        outer k ([],k.resume a) |>.2}

def native := project (sites r l b) l

variable {r l b}

theorem Ready.sitesReady (h : Ready r l pop p) (b : Resolver T ε P R) :
    Ready (sites r l b) l pop p :=
  ⟨h.before,h.comdat,h.globals,h.options,h.winners,h.classify,h.preCore⟩

theorem nativeSplit (h : Ready r l pop p) (b : Resolver T ε P R) :
    Split (sites r l b) pop (l.tail pop p.winners p.classes) := by
  intro a _
  simp only [sites,h.classify,h.winners,outer]
  cases (l.tail pop p.winners p.classes).resume a <;> rfl

/-- For the native continuation itself there is no Split premise.
The classification and winner equations are the original fork facts. -/
theorem nativeFinish (h : Ready r l pop p) (b : Resolver T ε P R) :
    (native r l b).finish pop =
      ((native r l b).bind pop).bind ((native r l b).bound pop) :=
  finish (h.sitesReady b) (nativeSplit h b)

theorem nativeError (h : Ready r l pop p) {e : ε}
    (failed : b.resolve pop p.winners = .error e) :
    execute (sites r l b) l pop = ([.callMut,.runResidual,.finishResidual],.error e) := by
  apply shortCircuit (h.sitesReady b)
  simp only [sites,h.winners,failed]
  rfl

/-- Keep the original four binding and diagnosis obligations. Neither
the caller control equation nor Split is a field of this interface. -/
theorem nativeGates (h : Ready r l pop p) (b : Resolver T ε P R)
    (kept : ∀ a, (native r l b).bind pop = .ok a → r.kept a = c.kept p.dropped)
    (binding : c.bind x us p.dropped p.winners =
      ((native r l b).bind pop).toOption.map r.binding)
    (bound : ∀ a, (native r l b).bind pop = .ok a →
      (native r l b).bound pop a = (r.diagnose pop a).bind r.checked)
    (diagnose : ∀ a, (native r l b).bind pop = .ok a →
      c.undefined x us (r.binding a) (c.kept p.dropped) =
        (r.diagnose pop a).toOption.map (fun _ => ())) :
    Gates (native r l b) pop p :=
  gates (h.sitesReady b) (nativeSplit h b) kept binding bound diagnose

#print axioms nativeGates
#print axioms nativeFinish
#print axioms nativeError
#print axioms stopped
#print axioms reached
#print axioms shortCircuit
#print axioms finish
#print axioms gates
#print axioms clash
end LinkReference.Equivalence.DriverFinishGate
