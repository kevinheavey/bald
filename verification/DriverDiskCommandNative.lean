import DriverDiskCommand

/-! Compare native projections without assuming equality of expansion
results. Different successful groups may carry different private data.
Only the settings and ordered raw rows pass through the worker law. -/
namespace LinkReference.Equivalence.DriverDiskCommand
open CoreLink (Files)
open LinkRoutes (Types Calls)
open DriverProductionRoot (Front Inputs Raw calls between)
open DriverProductionObserve (Native Intake serialGroups serial Entry Gates ReachedOutput)
open DriverCallerSelection (projected)
open DriverScopeJoin (Caller Execution Within)
open DriverFreshExits (argv)
open DriverScopeDisk (Reads Scope original)
open DriverUnifiedScope (InputKind snapshot)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {T : Types} {ε G P R D L : Type} {r : Native T ε G P R D L}
  {t : Calls T} {u : Caller r} {fs disk : Files} {k : InputKind}
  (settings : Context → T.Settings) (f : Front T) (raw : G → Inputs T.Object)

/-- The two fields changed by the script error context are precisely
the caller fields. Use the caller for this disk at both sites. -/
abbrev atDisk (u : Caller r) (d : Files) : Native T ε G P R D L :=
  {r with run := u.run, expanded := u.expanded d}

abbrev LocalIntake (u : Caller r) (d : Files) (c : Context) :=
  Intake (atDisk u d) f d (settings c)

def Rows {c} (i : LocalIntake settings f u fs c) : Prop :=
  ∀ g, r.expand fs argv = .ok g → i.raw g = raw g

/-- Just Intake.workers at the context returned on this disk. This law
does not require expansion to succeed, a load, or any caller reduction. -/
def Workers (r : Native T ε G P R D L) (d : Files) : Prop :=
  ∀ c, LinkEvaluate.go (context argv) d = .ok c →
    (r.expand d argv).toOption.map (fun g => (r.settings g,raw g)) =
      ((DriverProductionObserve.groups f d (settings c)).mapM id).map (settings c,·)

theorem ofIntake
    (h : ∀ c, LinkEvaluate.go (context argv) fs = .ok c →
      ∃ i : LocalIntake settings f u fs c, Rows settings f raw i) :
    Workers settings f raw r fs := by
  intro c ctx
  obtain ⟨i,rows⟩ := h c ctx
  refine Eq.trans ?_ i.workers
  change _ = (r.expand fs argv).toOption.map (fun g => (r.settings g,i.raw g))
  cases h : r.expand fs argv with
  | error => rfl
  | ok g => simp [Except.toOption,rows g h]

/-- The success observation retains more than the command. In the
failure case the worker comparison only observes absence. -/
theorem observe (a : Reads fs k) (w : Workers settings f raw r fs) :
    (r.expand fs argv).toOption.map (fun g => (r.settings g,raw g)) =
      DriverProductionRoot.openInputs (front settings f) fs argv := by
  have eq := w _ (prepared a)
  rw [serialGroups] at eq
  unfold DriverProductionRoot.openInputs
  rw [command settings f a]
  exact eq

theorem native (a : Reads fs k) (b : Reads disk k)
    (left : Workers settings f raw r fs) (right : Workers settings f raw r disk) :
    (projected r raw f).command fs argv = (projected r raw f).command disk argv := by
  have same := (observe settings f raw a left).trans
    ((opened settings f a b).trans (observe settings f raw b right).symm)
  have names := congrArg (Option.map fun pair => (pair.1,pair.2.map Raw.path)) same
  rw [Option.map_map,Option.map_map] at names
  exact names

/-- The caller can install different script error contexts at the two
sites. DriverDriveSites.project changes only run and expanded. Neither
is a field read by the batch projection. -/
theorem nativeTransport (a : Reads fs k) (b : Reads disk k)
    (left : Workers settings f raw r fs) (right : Workers settings f raw r disk)
    (e : Execution u (projected r raw f) t fs) :
    let c := projected r raw f
    (projected (atDisk u fs) raw f).command fs argv =
      (projected (atDisk u disk) raw f).command disk argv ∧
    Execution.check c t fs = Execution.check c t disk ∧
    LinkRoutes.Stage.link (calls c t) fs argv = LinkRoutes.Stage.link (calls c t) disk argv := by
  have same := native settings f raw a b left right
  exact ⟨same,e.transport a b same⟩

/-- The sample provides the successful expansion. On every other disk
recover a group from the worker equation and load that very group. The
two native populations need not be equal. No writer is required for a
refusal and no native expand equality or command equality is an input. -/
theorem joined
    (sample : ∀ k, Within k → ∃ e : Execution u (projected r raw f) t (snapshot k), e.Local k)
    (intake : ∀ fs k, Reads fs k → Within k →
      ∀ c, LinkEvaluate.go (context argv) fs = .ok c →
      ∃ i : LocalIntake settings f u fs c, Rows settings f raw i)
    (later : ∀ fs k, Reads fs k → Within k → ∀ g, r.expand fs argv = .ok g →
      ∀ pop, r.load g = .ok pop →
      ∃ p : DriverProductionObserve.Prepared (calls (projected r raw f) t) (r.settings g) (r.objects pop),
        Gates r pop p ∧ (k = .caller → ReachedOutput r pop p)) :
    SystemEquivalentIfFor DriverGnuDomain.inv Scope u.link ∧
    DrivesFor (i := between T) (calls (projected r raw f) t) DriverGnuDomain.inv serial Scope u.link := by
  apply DriverScopeJoin.joined sample
  intro d kind read within
  obtain ⟨base,_⟩ := sample kind within
  obtain ⟨i,_⟩ := intake d kind read within _ (prepared read)
  have same := native settings f raw read (original kind)
    (ofIntake settings f raw (intake d kind read within))
    (ofIntake settings f raw (intake _ kind (original kind) within))
  have cmd := same.trans base.cmd
  refine ⟨same,?_⟩
  obtain ⟨g,ok,eq⟩ := Option.map_eq_some_iff.mp cmd
  have start : r.expand d argv = .ok g := by
    cases h : r.expand d argv <;> rw [h] at ok
    · cases ok
    · cases Option.some.inj ok; rfl
  obtain ⟨pop,load,files⟩ := i.loaded g start
  have entry : Entry (atDisk u d) d argv g pop := ⟨i.run,start,i.expanded g start,load⟩
  obtain ⟨p,gs,out⟩ := later d kind read within g start pop load
  have x : r.settings g = r.settings base.g := congrArg Prod.fst eq
  have again := base.reread (original kind) read
  rw [← x] at again cmd
  have returned := (DriverCallerSelection.returned i start load).2.1
  have batch : i.raw g = base.batch := Option.some.inj (returned.symm.trans again)
  rw [batch] at files
  exact ⟨⟨g,pop,entry,cmd,base.batch,again,files,p,gs⟩,out⟩

#print axioms ofIntake
#print axioms observe
#print axioms native
#print axioms nativeTransport
#print axioms joined
end LinkReference.Equivalence.DriverDiskCommand
