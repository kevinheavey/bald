import DriverProductionObserveInput
import DriverProductionRefusal

/-! Recover the native binding operand from the selected prefix. Install
only the diagnostic guard. The other stage operations remain those of
the supplied front and tail. -/
namespace LinkReference.Equivalence.DriverMissingNative
open DriverProductionObserve DriverProductionRoot DriverProductionRefusal
open bald_undefined_diagnose
variable {T : LinkRoutes.Types} {ε G P R D L σ : Type}
  [Foreign σ] [Calls σ] {front : Front T} {tail : LinkRoutes.Calls T}
  {r : Native T ε G P R D L} {g : G} {pop : P}

def installed (f : Front T) (c : LinkRoutes.Calls T) (pick : Read (between T) σ) :
    LinkRoutes.Calls T :=
  { c with undefined := (connect (i := between T) (calls f c) pick).undefined }

private theorem stagePrefix {U : LinkRoutes.Types} {c : LinkRoutes.Calls U} {fs xs}
    {x : LinkRoutes.Program U} (sel : LinkRoutes.Stage.inputs c fs xs = some x) :
    LinkRoutes.Stage.bind c x.settings x.files = some x.binding ∧
    LinkRoutes.Stage.live c x.settings x.files x.binding = some x.live := by
  unfold LinkRoutes.Stage.inputs at sel
  simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at sel
  obtain ⟨⟨_,_⟩,_,_,_,_,_,_,hb,_,hl,rfl⟩ := sel
  exact ⟨hb,hl⟩

/-- Recover the returned batch and population, without requiring the
later Output obligation. The raw list is the one selected by the GNU
command, even if other settings could also parse these two files. -/
theorem enter {fs : CoreLink.Files} {x : DriverProductionRoot.Program T}
    (sel : LinkRoutes.Stage.inputs (calls front tail) fs DriverFreshExits.argv = some x)
    (intake : Intake r front fs x.settings)
    (command : front.command fs DriverFreshExits.argv = some (x.settings,DriverProductionObserve.paths)) :
    ∃ group population, Entry r fs DriverFreshExits.argv group population ∧
      r.settings group = x.settings ∧ r.objects population = x.files := by
  obtain ⟨⟨xs,cmd⟩,objs,_,_⟩ := LinkRoutes.known sel
  change (calls front tail).openInputs fs DriverFreshExits.argv = some (x.settings,xs) at cmd
  rw [opened front tail command] at cmd
  obtain ⟨_,batch,_⟩ := Option.map_eq_some_iff.mp cmd
  rw [objects front tail command,batch] at objs
  have raw := intake.workers
  erw [serialGroups (T := T) (front := front) (fs := fs) (x := x.settings),batch] at raw
  obtain ⟨group,expanded,values⟩ := Option.map_eq_some_iff.mp raw
  have first : r.expand fs DriverFreshExits.argv = .ok group := by
    cases h : r.expand fs DriverFreshExits.argv <;> rw [h] at expanded
    · cases expanded
    · cases Option.some.inj expanded; rfl
  obtain ⟨population,loaded,objectsEq⟩ := intake.loaded group first
  refine ⟨group,population,⟨intake.run,first,intake.expanded group first,loaded⟩,
    congrArg Prod.fst values,?_⟩
  exact objectsEq.trans ((congrArg (List.map Raw.object) (congrArg Prod.snd values)).trans
    (Option.some.inj objs))

variable {pick : Read (between T) σ}
  {p : DriverProductionObserve.Prepared (calls front (installed front tail pick)) (r.settings g) (r.objects pop)}

/-- Neither a successful native bind nor a successful diagnostic is an
input. Prepared fixes the two earlier fork results and rules out GC. -/
theorem binding {fs xs b live}
    (sel : LinkRoutes.Stage.inputs (calls front tail) fs xs =
      some ⟨r.settings g,r.objects pop,b,live⟩)
    (gates : Gates r pop p) :
    ∃ a, r.bind pop = .ok a ∧ r.binding a = b ∧
      tail.kept p.dropped = live ∧ r.kept a = live := by
  obtain ⟨hb,hl⟩ := stagePrefix sel
  let c := calls front (installed front tail pick)
  change LinkRoutes.Stage.bind c (r.settings g) (r.objects pop) = some b at hb
  change LinkRoutes.Stage.live c (r.settings g) (r.objects pop) b = some live at hl
  unfold LinkRoutes.Stage.bind c at hb
  unfold LinkRoutes.Stage.live c at hl
  simp only [p.comdat,p.globals,Option.bind_eq_bind,Option.bind_some] at hb
  simp only [p.comdat,p.off,Option.bind_eq_bind,Option.bind_some,Bool.false_eq_true,
    ite_false,Option.pure_def,Option.some.injEq] at hl
  have eq := gates.bind.symm.trans hb
  cases bound : r.bind pop with
  | error e => rw [bound] at eq; contradiction
  | ok a =>
    rw [bound] at eq
    exact ⟨a,rfl,Option.some.inj eq,hl,(gates.kept a bound).trans hl⟩

/-- The installed guard erases the payload but still determines the
native tag. A fallback, panic or divergence cannot supply this witness. -/
theorem sites {a : R} {j : Job σ}
    (gates : Gates r pop p) (bound : r.bind pop = .ok a)
    (chosen : pick ⟨r.settings g,r.objects pop,r.binding a,r.kept a⟩ = some j)
    {e back} (actual : j.call = Aeneas.Std.Result.ok (.Err e,j.res,back)) :
    let c := installed front tail pick
    c.bind (r.settings g) (r.objects pop) p.dropped p.winners = some (r.binding a) ∧
    c.undefined (r.settings g) (r.objects pop) (r.binding a) (c.kept p.dropped) = none ∧
    ∃ err, r.diagnose pop a = .error err := by
  rw [gates.kept a bound] at chosen
  let x : DriverProductionRoot.Program T := ⟨r.settings g,r.objects pop,r.binding a,tail.kept p.dropped⟩
  have observed : observe (pick x) = .returned (.error e) := by
    rw [show pick x = some j from chosen]
    exact (error_iff j e).mpr ⟨_,_,actual⟩
  have refused := connected (i := between T) (calls front tail) pick x (.error e) observed
  refine ⟨gates.bind.trans ?_,refused,?_⟩
  · rw [bound]; rfl
  have h := (gates.diagnose a bound).symm.trans refused
  cases hd : r.diagnose pop a with
  | error err => exact ⟨err,rfl⟩
  | ok d => rw [hd] at h; contradiction

#print axioms enter
#print axioms binding
#print axioms sites
end LinkReference.Equivalence.DriverMissingNative
