import DriverRouteFresh

namespace LinkReference.Equivalence.DriverRouteFresh
open CoreLink (Files)
open LinkRoutes LinkSchedule DriverRouteEvidence
open DriverFreshExits (Fresh Pool argv branch proceeds ordinary_guards)
open SystemLink.Meaning (Selection Covers)

variable {i : Between} {c : Calls i.types} {mix : Nat → List Stores → ByteArray}
  {fs : Files} {j : Command.Job} {p : Selection} {d : Checks}
  {s : DriverFreshExits.State} {pool : Pool} {calls : List (Atom Call)}

/-- The materialized objects of this replay are the direct inputs, in
order. Read e_machine from their ELF64 little-endian headers. Freshness
alone does not say that an ELF object is for x86-64. -/
structure Materialized (fs : Files) (bytes : i.Object → ByteArray)
    (t : LinkRoutes.State i.types) : Prop where
  files : ∃ a b, t.objects = some [a,b] ∧ fs.read "a.o" = some (bytes a) ∧
    fs.read "b.o" = some (bytes b)
  target : ∀ path ∈ ["a.o","b.o"], ∀ b, fs.read path = some b → Relr.Elf.number b 18 2 = 62

def machines (bytes : i.Object → ByteArray) (t : LinkRoutes.State i.types) : List Nat :=
  (t.objects.getD []).map fun obj => Relr.Elf.number (bytes obj) 18 2

theorem safe {bytes : i.Object → ByteArray} {t : LinkRoutes.State i.types}
    (hand : HandsFor DriverFreshExits.driver fs argv j)
    (objects : Materialized fs bytes t) (extracted : DirectOrder d.extracted)
    (visits : DirectOrder d.visits) : risk j d (machines bytes t) = ⟨false,false,false⟩ := by
  obtain ⟨a,b,files,left,right⟩ := objects.files
  have ms : ∀ m ∈ machines bytes t, m = 62 := by
    unfold machines
    rw [files]
    change ∀ m ∈ [Relr.Elf.number (bytes a) 18 2,Relr.Elf.number (bytes b) 18 2], m = 62
    simp [objects.target "a.o" (by simp) _ left,objects.target "b.o" (by simp) _ right]
  rw [risk,(options hand).1,ranks extracted,ranks visits,
    show previousLibrary argv = false from by decide,native ms]
  rfl

/-- Control the three loose edges independently. The error before
prepare_loaded, the select and parse errors, and both selection arms
remain possible. No checks for the raw path are claimed here. -/
def guarded (g : Risks) : Words
  | .prepare => after_ (chain [] [{ enter .loaded with loose := g.resume }])
  | .population =>
    let arm := fun f => chain [] [{ enter f with loose := g.reports },
      { can .parse with loose := g.order }]
    arm .select ++ arm .selectBeside
  | f => DriverFreshExits.early table true false f

def clear : Risks := ⟨false,false,false⟩

/-- These exclusions hold locally even on error paths. In particular
a foreign error in prepare must precede the call to prepare_loaded.
The checks do not assume a successful Returns or a clean trace. -/
theorem exclusions {bytes : i.Object → ByteArray} {t : LinkRoutes.State i.types}
    (hand : HandsFor DriverFreshExits.driver fs argv j)
    (objects : Materialized fs bytes t) (extracted : DirectOrder d.extracted)
    (visits : DirectOrder d.visits) :
    let words := guarded (risk j d (machines bytes t))
    (∀ w ∈ words .population, Event.foreign ∉ w.events) ∧
    (∀ w ∈ words .prepare, Event.foreign ∈ w.events → w = ⟨[.foreign],false⟩) := by
  rw [safe hand objects extracted visits]
  decide

/-- Only table inclusion is needed. In particular we do not require
absence of foreign errors in the remaining functions. -/
theorem included : Accounts False (guarded clear) := by
  intro f w mem
  refine ⟨?_,fun h => h.elim⟩
  cases f <;> try exact mem
  all_goals revert w; decide

/-- As in DriverFreshExits.observed, on escape there is no obligation
to exhibit a retained word. The loaded observation uses the actual
guards, before any proof that the corresponding edges are absent. -/
def observed (fs : Files) (j : Command.Job) (p : Selection) (s : DriverFreshExits.State)
    (pool : Pool) (d : Checks) (ms : List Nat) (calls : List (Atom Call)) : Prop :=
  match branch fs s j pool with
  | .proceed false =>
    Returns (route (guarded (risk j d ms)) (next (layout j p.options d))) .link true calls
  | _ => True

/-- The successful case of DrivesFor at a single asked command. Both
the schedule and the stage execution refer to the original observations. -/
theorem execution {bytes : i.Object → ByteArray} {t : LinkRoutes.State i.types} {out : ByteArray}
    (asked : AsksSystemFor DriverFreshExits.driver fs argv p)
    (hand : HandsFor DriverFreshExits.driver fs argv j)
    (fresh : Fresh fs s) (objects : Materialized fs bytes t)
    (extracted : DirectOrder d.extracted) (visits : DirectOrder d.visits)
    (got : ∀ b ∈ d.scans, b = false)
    (obs : observed fs j p s pool d (machines bytes t) calls)
    (run : replay c mix fs argv calls (start c) = some t) (output : t.out = some out) :
    Returns (route (guarded clear) .settled) .link true calls ∧
    Returns table .link true calls ∧ Does c mix fs argv (start c) calls t ∧
      Atom.foreign ∉ calls ∧ t.out = some out := by
  have cover : Covers p.options = true := by obtain ⟨_,_,_,h,_⟩ := asked; exact h
  unfold observed at obs
  rw [proceeds (ordinary_guards fresh hand),safe hand objects extracted visits] at obs
  have done := settled (inv := DriverFreshExits.driver) (files := fs) (args := argv)
    ⟨hand,p.options,cover,rfl⟩ (ordinary hand cover got)
  rw [done] at obs
  refine ⟨obs,?_⟩
  obtain ⟨n,within⟩ := obs
  have valid : Returns table .link true calls :=
    ⟨n,(DriverRouteEvidence.lift (accounts_route included) within).1⟩
  refine ⟨valid,replay_sound run,?_,output⟩
  intro mem
  exact Bool.noConfusion ((faults table honest valid).mpr ⟨.foreign,mem,True.intro⟩)

#print axioms safe
#print axioms exclusions
#print axioms included
#print axioms execution
end LinkReference.Equivalence.DriverRouteFresh
