import DriverSuccessGatesCalls

/-! Local correspondence at one population. The upstream theorem supplies
Return and the empty-name diagnostic on the same restored state. -/
namespace LinkReference.Equivalence.DriverSuccessGates
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverProductionRefusal DriverDiagnosedBinder DriverDiagnoseJoin DriverDiagClosed
open DriverProductionObserve (Native Gates)
open DriverProductionRoot (Front calls)
open bald_resolve_shard_state (ShardLists)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {δ α β ε G P R D L : Type} [Foreign δ] [SharedTypes.Foreign α]
  [bald_resolve_shard_state.Foreign β] {i : BaldStage.Inner}
  (s : Readers i α δ β) (k : Carrier δ ε P R D)
  (r : Native (i.types α) ε G P R D L) (front : Front (i.types α))
  (tail : LinkRoutes.Calls (i.types α)) (g : G) (pop : P)
  (p : DriverProductionObserve.Prepared (calls front tail) (r.settings g) (r.objects pop))

def prepared : DriverProductionObserve.Prepared (calls front (table s tail)) (r.settings g) (r.objects pop) :=
  ⟨p.shards,p.dropped,p.classes,p.globals,p.comdat,p.classify,p.off,p.ordinary⟩

def program (j : Job δ) : BaldStage.Program α :=
  ⟨r.settings g,r.objects pop,binding s.convert j,kept (s.masks p.dropped)⟩

/-- Match the native fork observations to the same argument tuple.
At this point neither reader has been asked for an answer. -/
structure Forks (e : Entry δ β) : Prop where
  settings : k.settings pop = r.settings g
  globals : (r.globals pop).toOption = tail.globals (r.settings g) (r.objects pop)
  comdat : (r.comdat pop).toOption = tail.comdat (r.settings g) (r.objects pop)
  classify : (r.classify pop).toOption = tail.classify (r.settings g) (r.objects pop) p.dropped
  winners : r.winners pop = p.winners
  entry : s.entry (r.settings g) (r.objects pop) p.dropped p.winners = some e
  discarded : e.args.discarded = s.masks p.dropped

private theorem returnedOk {X : Type} {v : Except ε X} {x} (h : v.toOption = some x) :
    v = .ok x := by
  cases v with
  | error => cases h
  | ok => exact congrArg Except.ok (Option.some.inj h)

variable (e : Entry δ β) (rest : Res δ) (lists : ShardLists) (restored : Res δ)

def writeback (z later : Res δ) : Res δ := {z with file_globals := later.file_globals}

theorem closureJob (q : Path δ) (h : Return e q (e.bound rest lists) restored) :
    collect e = some (e.bound rest lists) := by
  change ((e.returned (e.bound rest lists)).bind fun result =>
    (DriverBinderResult.continueOk result).bind fun res =>
      some (⟨e.diagnostics,res,e.args⟩ : Job δ)) = _
  rw [h.returned]
  rfl

theorem arrived {q : Path δ} {j : Job δ} (h : Return e q j restored)
    (empty : names q = ok (Slice.new String)) :
    diagnostic q j = some (actual j restored) := by
  have postCall := h.arrives
  rw [h.continued,Option.bind_some] at postCall
  rw [diagnostic,postCall]
  simp only [Option.bind_eq_bind,Option.bind_some,empty]
  rfl

/-- The successful gates and both native payloads. The store receives
the actual back function. Even a failing checked continuation is allowed. -/
def Delivered (j : Job δ) (z : Res δ) : Prop :=
  let n := native s k r
  let a := k.pack pop j
  let d := k.store pop a z (writeback z)
  Gates n pop (prepared s r front tail g pop p) ∧
  n.bind pop = .ok a ∧ n.binding a = binding s.convert j ∧
  n.kept a = kept j.args.discarded ∧
  n.diagnose pop a = .ok d ∧ n.finish pop = r.checked d

theorem gates (fork : Forks s k r front tail g pop p e)
    (read : e.read = some (e.bound rest lists))
    (pick : s.pick (program s r front tail g pop p (e.bound rest lists)) = some e)
    (q : Path δ) (path : s.path (e.bound rest lists) = q)
    (h : Return e q (e.bound rest lists) restored)
    (empty : names q = ok (Slice.new String))
    (yes : @Success δ _ q.installed (actual (e.bound rest lists) restored)) :
    Delivered s k r front tail g pop p (e.bound rest lists) restored := by
  let j := e.bound rest lists
  subst q
  let _ : Calls δ := (s.path (e.bound rest lists)).installed
  let n := native s k r
  let a := k.pack pop j
  let d := k.store pop a restored (writeback restored)
  have drop := returnedOk (fork.comdat.trans p.comdat)
  have atDiag := arrived e restored h empty
  have bound : n.bind pop = .ok a := by
    change bindAt s k r pop = _
    rw [bindAt,drop]
    simp only [Except.bind,fork.settings,fork.winners,fork.entry,Option.bind_eq_bind,
      Option.bind_some,closureJob e rest lists restored _ h]
    rfl
  have view : n.binding a = binding s.convert j := by
    simp only [n,native,a,k.recover]
    rfl
  have mask : n.kept a = kept j.args.discarded := by
    simp only [n,native,a,k.recover]
  have diagnosed : n.diagnose pop a = .ok d := by
    change diagnoseAt s k r pop (k.pack pop (e.bound rest lists)) = _
    simp only [diagnoseAt,k.recover,atDiag]
    erw [yes.call]
    rfl
  have first : n.finish pop = (n.bind pop).bind (n.bound pop) :=
    routes (n.bind pop) (n.bound pop) (r.finish pop)
  have second : ∀ b, n.bound pop b = (n.diagnose pop b).bind r.checked :=
    fun b => routes (n.diagnose pop b) r.checked (r.bound pop b)
  have routed : n.finish pop = r.checked d := by
    rw [first,bound]
    change n.bound pop a = _
    rw [second,diagnosed]
    rfl
  refine ⟨⟨returnedOk (fork.globals.trans p.globals),drop,fork.winners,
    returnedOk (fork.classify.trans p.classify),?_,first,?_,fun b _ => second b,?_⟩,
    bound,view,mask,diagnosed,routed⟩
  · intro b hb
    cases Except.ok.inj (bound.symm.trans hb)
    rw [mask]
    exact congrArg kept fork.discarded
  · rw [bound]
    change (table s tail).bind (r.settings g) (r.objects pop) p.dropped p.winners =
      some (n.binding a)
    rw [view]
    simp only [table,fork.entry,read]
    rfl
  · intro b hb
    cases Except.ok.inj (bound.symm.trans hb)
    rw [diagnosed,view]
    change guardAt s (program s r front tail g pop p (e.bound rest lists)) _ = some ()
    simp only [guardAt,pick,Option.bind_eq_bind,Option.bind_some,read,atDiag]
    erw [yes.observed]
    rfl

/-- DriverDriveSites.project updates just these two functions. Apply
this with DriverRefusalDisk.entry for the pilot disk. No assumptions
on display, rewriting, the output fields or the writer's result. -/
theorem Delivered.entry {j : Job δ}
    (h : Delivered s k r front tail g pop p j restored)
    (run : CoreLink.Files → List String → Except ε ByteArray)
    (expanded : G → Except ε ByteArray) {disk : CoreLink.Files} {argv : List String}
    (start : DriverProductionObserve.Entry
      {native s k r with run := run, expanded := expanded} disk argv g pop) :
    Gates {native s k r with run := run, expanded := expanded} pop
      (prepared s r front tail g pop p) ∧
    run disk argv = r.checked (k.store pop (k.pack pop j) restored (writeback restored)) := by
  obtain ⟨gs,_,_,_,_,finish⟩ := h
  exact ⟨⟨gs.globals,gs.comdat,gs.winners,gs.classify,gs.kept,gs.finish,
    gs.bind,gs.bound,gs.diagnose⟩,start.result.trans finish⟩

#print axioms Delivered.entry
#print axioms closureJob
#print axioms arrived
#print axioms gates
end LinkReference.Equivalence.DriverSuccessGates
