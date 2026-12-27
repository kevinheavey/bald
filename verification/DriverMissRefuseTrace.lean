import DriverPairClashDomainRoute

/-! Construct the no-GC failure run from stage inputs. The schedule is
the existing table path for the direct pair. The data and the diagnostic
may come from any selection satisfying the row correspondence. -/
namespace LinkReference.Equivalence.DriverMissRefuseTrace
open LinkRoutes LinkSchedule DriverMissingStrong DriverRouteEvidence
open DriverGnuDomain.MissingPair.Direct (trace returns)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def before : List (Atom Call) :=
  [.openInputs,.select,.parse,.comdat,.globals,.winners,.classify,.bind,.keepAll].map
    (fun k : Call => .call k true)

theorem path : Returns LinkRoutes.table .link false
    (before ++ [.call Call.undefined false]) ∧
    .foreign ∉ before ++ [.call Call.undefined false] :=
  ⟨returns,by decide⟩

variable {i : Between} {c : Calls i.types} {fs xs} {x : LinkRoutes.Program i.types}
    {mix : Nat → List Stores → ByteArray}

/-- State immediately before calling undefined. In particular this is
not a blocked call (outer none). -/
structure AtCheck (x : LinkRoutes.Program i.types) (s : State i.types) : Prop where
  command : ∃ paths, s.command = some (x.settings,paths)
  objects : s.objects = some x.files
  binding : s.binding = some x.binding
  live : s.live = some x.live
  unchecked : s.checked = none
  unwritten : s.out = none

theorem reachCheck (mix : Nat → List Stores → ByteArray)
    (selected : Stage.inputs c fs xs = some x) (off : c.collects x.settings = false)
    (classes : (Ideal.classes c fs xs).isSome = true) :
    ∃ s, Does c mix fs xs (start c) before s ∧ AtCheck x s := by
  simp only [Stage.inputs,Stage.bind,Stage.live,Option.bind_eq_bind,Option.pure_def,
    Option.bind_eq_some_iff,Option.some.injEq] at selected
  obtain ⟨⟨cfg,paths⟩,cmd,raw,read,us,parse,b,⟨d,drop,g,globals,bind⟩,l,⟨d',drop',live⟩,rfl⟩ :=
    selected
  change c.collects cfg = false at off
  cases Option.some.inj (drop.symm.trans drop')
  simp [off] at live
  subst l
  have objs : Ideal.objects c fs xs = some us := by
    simp [Ideal.objects,Ideal.raw,Ideal.command,cmd,read,parse]
  simp [Ideal.classes,Ideal.dropped,objs,Ideal.command,cmd,drop] at classes
  obtain ⟨k,classify⟩ := Option.isSome_iff_exists.mp classes
  let s := {start c with
    command := some (cfg,paths), raw := some raw, objects := some us,
    dropped := some d, shards := some g, winners := some (c.winners cfg us d g),
    classes := some k, binding := some b, live := some (c.kept d)}
  refine ⟨s,replay_sound ?_,⟨⟨paths,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩⟩
  simp [before,replay,act,cmd,read,parse,drop,globals,classify,bind,off,s,start]
  rfl

private theorem append {s t u : State i.types} {as bs}
    (first : Does c mix fs xs s as t) (last : Does c mix fs xs t bs u) :
    Does c mix fs xs s (as ++ bs) u := by
  induction first with
  | nil => exact last
  | returned h _ ih => exact .returned h (ih last)
  | failed h _ ih => exact .failed h (ih last)
  | foreign _ ih => exact .foreign (ih last)

/-- A fixed prefix determines its final state, including across failed
calls, which leave the state unchanged. -/
theorem suffix {s t u : State i.types} {as bs}
    (first : Does c mix fs xs s as t) (whole : Does c mix fs xs s (as ++ bs) u) :
    Does c mix fs xs t bs u := by
  induction first with
  | nil => exact whole
  | returned step _ ih =>
    cases whole with
    | returned step' rest =>
      cases Option.some.inj (Option.some.inj (step.symm.trans step'))
      exact ih rest
  | failed _ _ ih =>
    cases whole with
    | failed _ rest => exact ih rest
  | foreign _ ih =>
    cases whole with
    | foreign rest => exact ih rest

variable {p : SystemLink.Meaning.Selection} {a : SystemLink.Atom} {r : SystemLink.Reloc}
    {chosen : SystemLink.Stages.Chosen} {rows : DriverMissingStrong.Table}
    {uses : List (Nat × SystemLink.Reloc)}

/-- The one-way check obligation is local to the selected inputs. It
neither requires a successful scan nor specifies a driver response. -/
theorem diagnosed (mix : Nat → List Stores → ByteArray)
    (selected : Stage.inputs c fs xs = some x) (off : c.collects x.settings = false)
    (classes : (Ideal.classes c fs xs).isSome = true)
    (root : RootUse p a r) (missing : p.plan.lacks (p.link.key a.file r.symbol) = true)
    (fit : chosen.Fits p) (track : Tracks p chosen rows) (kept : chosen.uses p ⊆ uses)
    (pass : c.undefined x.settings x.files x.binding x.live = some () → rows.errors uses = []) :
    ∃ id s, rows.lookup a.file r.symbol = some id ∧ id ∈ rows.errors uses ∧
      AtCheck x s ∧ act c mix fs xs s .undefined = some none ∧
      Returns LinkRoutes.table .link false trace ∧ .foreign ∉ trace ∧
      Does c mix fs xs (start c) trace s := by
  obtain ⟨id,key,bad⟩ := diagnostic (evidence root fit missing) track kept
  have fail : c.undefined x.settings x.files x.binding x.live = none := by
    cases h : c.undefined x.settings x.files x.binding x.live with
    | none => rfl
    | some value => rw [pass h] at bad; cases bad
  obtain ⟨s,run,ready⟩ := reachCheck mix selected off classes
  obtain ⟨paths,cmd⟩ := ready.command
  have step : act c mix fs xs s .undefined = some none := by
    simp [act,cmd,ready.objects,ready.binding,ready.live,fail]
  exact ⟨id,s,key,bad,ready,step,path.1,path.2,
    append run (bs := [.call Call.undefined false]) (.failed step .nil)⟩

/-- A counterfactual for isolating the fault. No other stage changes. -/
def unchecked (c : Calls i.types) : Calls i.types :=
  {c with undefined := fun _ _ _ _ => some ()}

private theorem otherFailure {h : i.types.Hints} {k : Call}
    (bad : Ideal.fails c fs xs h k) (other : k ≠ .undefined) :
    Ideal.fails (unchecked c) fs xs h k := by
  cases k <;> first | exact bad | contradiction

private theorem sameRound {h : i.types.Hints} (round : Stage.Round c x h) :
    Stage.Round (unchecked c) x h := by
  induction round with
  | first => exact .first
  | next _ addr next ih => exact .next ih addr next

/-- Even with different fork interleavings, any failed stage must be
undefined if the same pipeline succeeds with just that check disabled. -/
theorem onlyFailure (faith : Faithful c fs xs) (threads : Threads mix)
    (control : (Stage.link (unchecked c) fs xs).isSome = true)
    {s t events k} (run : Does c mix fs xs s events t)
    (agree : Agrees c fs xs s) (mem : .call k false ∈ events) : k = .undefined := by
  induction run with
  | nil => cases mem
  | returned step _ ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
    exact ih (act_agrees faith threads agree step) tail
  | foreign _ ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
    exact ih agree tail
  | failed step _ ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
      apply Classical.byContradiction
      intro other
      have bad := otherFailure (act_fails faith threads agree step) other
      have no := fails_link (fun p hp => sameRound (agree.round p hp)) bad
      rw [no] at control
      cases control
    exact ih agree tail

/-- One clean failure fixes the result of every execution. Under the
control above it also determines the failing call of every clean run. -/
theorem allRoutes (faith : Faithful c fs xs) (threads : Threads mix)
    (control : (Stage.link (unchecked c) fs xs).isSome = true)
    {t} (witness : Does c mix fs xs (start c) trace t)
    {r events s} (route : Returns LinkRoutes.table .link r events)
    (run : Does c mix fs xs (start c) events s) :
    r = false ∧ (if r then s.out else none) = none ∧
      (.foreign ∉ events → .call Call.undefined false ∈ events) := by
  have no := (LinkRoutes.driver faith threads path.1 witness).2 rfl path.2
  cases r with
  | true =>
    obtain ⟨_,_,ok⟩ := (LinkRoutes.driver faith threads route run).1 rfl
    rw [no] at ok
    cases ok
  | false =>
    refine ⟨rfl,rfl,fun clean => ?_⟩
    obtain ⟨e,mem,bad⟩ := (faults _ LinkRoutes.honest route).mp rfl
    cases e with
    | foreign => exact absurd mem clean
    | call k b =>
      cases bad
      rw [onlyFailure faith threads control run start_agrees mem] at mem
      exact mem

#print axioms path
#print axioms suffix
#print axioms reachCheck
#print axioms diagnosed
#print axioms onlyFailure
#print axioms allRoutes
end LinkReference.Equivalence.DriverMissRefuseTrace
