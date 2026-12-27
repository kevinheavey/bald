import DriverProductionGuardsCalls
import DriverProductionGuardsCache

/-! Production guards for stripped, static GNU commands with any number
of direct inputs in DriverGuardBound. No construction of a second driver
representation. The integration point is a projection from Between.Settings
to the GC field read by finish, on successful opens only. -/
namespace LinkReference.Equivalence.DriverProductionGuards
open CoreLink (Files Snapshot)
open DriverGnuDomain DriverGuardBound LinkRoutes LinkSchedule

/-- LayoutArgs::default and bald-args-plain. This scan is only justified
for this response-free grammar. Neither option argument is a switch,
and direct file names have an alphanumeric first character. -/
def gcSections (words : List String) := words.foldl (fun prior w =>
  match w with
  | "--gc-sections" => true
  | "--no-gc-sections" => false
  | _ => prior) false

variable {fs : Files} {ps : List String} {s : DriverFreshExits.State}

theorem switches (domain : Domain fs (argv true ps)) :
    gcSections (argv true ps) = false ∧ (command ps).gc = false := by
  refine ⟨?_,rfl⟩
  have clean : ∀ p ∈ ps, path p = true := fun p hp => (DriverDomainOpen.directOfDomain domain p hp).1
  clear domain
  change gcSections ps = false
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have good := clean p List.mem_cons_self
    simp only [path,Bool.and_eq_true] at good
    have first := good.1.2
    have yes : p ≠ "--gc-sections" := by rintro rfl; contradiction
    have no : p ≠ "--no-gc-sections" := by rintro rfl; contradiction
    have step := ih (fun q h => clean q (.tail _ h))
    unfold gcSections at *
    rw [List.foldl_cons]
    split <;> first | contradiction | exact step

/-- Read the flag through the same successful interpretation as HandsFor.
This does not assume that the production parser or the input calls succeed. -/
theorem parsed_gc (domain : Domain fs (argv true ps)) {parsed : Command.State}
    (ok : (inv.interpret (argv true ps) : Snapshot _).run fs = .ok parsed) :
    parsed.job.gc = gcSections (argv true ps) := by
  rw [DriverStripParity.parsed domain] at ok
  cases Except.ok.inj ok
  exact (switches domain).1.symm

variable {i : Between} {c : Calls i.types} {inspect : Inspect i.types}

/-- For a producer assembling Calls from component functions. All
fallible fields are inherited verbatim, including select, globals,
edges, bind, classify and undefined. Only one layout field needs to
agree with the reference parser, after the policy edits in finish. -/
def Reads (c : Calls i.types) (fs : Files) (args : List String) (layout : i.Settings → Bool) : Prop :=
  ∀ x xs, c.openInputs fs args = some (x,xs) →
    ∃ state : Command.State, (inv.interpret args : Snapshot _).run fs = .ok state ∧ layout x = state.job.gc

variable {layout : i.Settings → Bool}

theorem of_settings (domain : Domain fs (argv true ps))
    (field : Reads c fs (argv true ps) layout) :
    Wiring (connect c layout inspect) fs (argv true ps) false inspect := by
  apply connected
  intro x xs opened
  obtain ⟨state,ok,equal⟩ := field x xs opened
  exact equal.trans ((parsed_gc domain ok).trans (switches domain).1)

/-- Direct entry point for the production root. No hypothesis on the
base driver's overlaps, collects, edges or either marking function.
All inputs to resolve_mid come from the original fallible calls. -/
theorem from_open (domain : Domain fs (argv true ps)) (field : Reads c fs (argv true ps) layout)
    (tests : Inspect i.types) :
    let args := argv true ps
    let driver := connect c layout tests
    (Separated driver fs args → Faithful driver fs args) ∧
    ∀ x xs raw us d shards, c.openInputs fs args = some (x,xs) →
      c.select fs x xs = some raw → raw.mapM c.parse = some us →
      c.comdat x us = some d → c.globals x us = some shards →
      let w := c.winners x us d shards
      driver.overlaps x us w = false ∧ Ideal.edges driver fs args = none ∧
      Ideal.binding driver fs args = c.bind x us d w ∧
      Ideal.live driver fs args = (c.bind x us d w).map (fun _ => c.kept d) := by
  have wire := of_settings (inspect := tests) domain field
  exact ⟨faithful wire,fun _ _ _ _ _ _ opened sel parsed drop globals =>
    resolve_off wire opened sel parsed drop globals⟩

/-- The same bound for an existing Calls implementation exposing the
two source equations. No claims about unreachable inputs to overlaps. -/
theorem of_calls (domain : Domain fs (argv true ps))
    (fields : Wiring c fs (argv true ps) (gcSections (argv true ps)) inspect) :
    Wiring c fs (argv true ps) false inspect := by
  rwa [(switches domain).1] at fields

/-- Join the cache and call results at the exact resolution prefix.
Neither a successful edge computation nor a successful resolve_finish
is required. Record is computed independently from the marking choice. -/
theorem production (rawInputs : Raw fs ps) (cold : Cold fs s)
    (fields : Wiring c fs (argv true ps) (gcSections (argv true ps)) inspect)
    (policy : Cache.Policy) (only : Bool)
    {x xs raw us d shards}
    (opened : c.openInputs fs (argv true ps) = some (x,xs))
    (selected : c.select fs x xs = some raw) (parsed : raw.mapM c.parse = some us)
    (dropped : c.comdat x us = some d) (globals : c.globals x us = some shards) :
    let j := command ps
    let args := argv true ps
    let w := c.winners x us d shards
    let tests := inspect x us w
    let compute := fun _ : Unit => c.edges x us
    HandsFor inv fs args j ∧ DriverFreshExits.Guards fs s j ∧
    (∀ pool, DriverFreshExits.branch fs s j pool = .proceed false) ∧
    Cache.layout (Cache.initial s j args policy) policy = false ∧
    Cache.record (Cache.recorder fs s j args policy).1 only = false ∧
    c.collects x = false ∧ prepass (c.collects x) compute = some none ∧
    overlapGC (c.collects x) tests = false ∧ c.overlaps x us w = false ∧
    Ideal.binding c fs args = c.bind x us d w ∧
    Ideal.live c fs args = (c.bind x us d w).map (fun _ => c.kept d) ∧
    ∀ work, prepass (c.collects x) compute = some work →
      ∀ r ok events, Returns table (.run (arm (c.collects x) work tests) r) ok events → Ordinary events := by
  have wire := of_calls rawInputs.domain fields
  have off := wire.layout x xs opened
  obtain ⟨disabled,_,binding,live⟩ := resolve_off wire opened selected parsed dropped globals
  have no := disabled_arm off (fun _ => c.edges x us) (inspect x us (c.winners x us d shards))
    (fun _ => false)
  obtain ⟨hands,guards,go,_⟩ := DriverGuardBound.bound rawInputs cold none none
  obtain ⟨_,room,_,record⟩ := Cache.disabled rawInputs.domain s policy only
  exact ⟨hands,guards,go,room,record,
    off,no.1,no.2.1,disabled,binding,live,fun _ atWork r _ _ => reached off atWork (inspect x us (c.winners x us d shards)) r⟩

#print axioms switches
#print axioms parsed_gc
#print axioms of_settings
#print axioms from_open
#print axioms of_calls
#print axioms production
end LinkReference.Equivalence.DriverProductionGuards
