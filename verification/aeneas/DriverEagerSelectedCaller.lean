import DriverEagerSelectedOperands
import DriverOnepassRoute
import DriverEagerPopulation

/-! Fill the selector cut of the normal prepare_population projection.
The report writer, trace and materializer are left exactly as supplied. -/
open Aeneas Aeneas.Std bald_resolve_extract_types
open DriverOnepassRoute (prepareLoaded gnuInputs Ordinary report Route consume initial)
open DriverEagerPopulation (allLive)

namespace LinkReference.Equivalence.DriverEagerSelected
variable {σ : Type} [Foreign σ]
variable (k : Labels σ) (r : Roots) (extra : List bald_script_name.Name)
variable (word : Obj → UInt32) (par storage records analyze : Obj)

def route (xs : List Obj) :=
  prepareLoaded word par storage records analyze (options k r extra)
    (xs.map DriverOnepassRoute.LoadedFile.eager)

theorem operands (xs : List Obj) (gnu : r.ld_lld = false)
    (names : r.undefined.val = r.forced.val ++ extra) :
    gnuInputs par storage xs (options k r extra) none = args k r par storage xs := by
  simp [gnuInputs, options, args, rootsView, names, gnu]

theorem scanned (xs : List Obj) (gnu : r.ld_lld = false)
    (names : r.undefined.val = r.forced.val ++ extra)
    (regular : ∀ x ∈ xs, Ordinary (word x)) :
    route k r extra word par storage records analyze xs =
      .engine true .scanned (args k r par storage xs) none := by
  have eq := DriverOnepassRoute.routed word par storage records analyze (options k r extra)
    gnu rfl xs regular
  change route k r extra word par storage records analyze xs =
    .engine true .scanned (gnuInputs par storage xs (options k r extra) none) none at eq
  rw [operands k r extra par storage xs gnu names] at eq
  exact eq

variable [Calls σ]

/-- Apply the reached calls to the operands carried by the engine branch.
The initial mutex slot is fresh, without an intervening publication. -/
noncomputable def consumeRoute (r : Roots) (out : Route Obj) :=
  match out with
  | .engine _ _ actual _ => consume (fun s : Selection => s.live.val) initial (engine r actual)
  | _ => none

noncomputable def select (xs : List Obj) : Option DriverEagerPopulation.Selection :=
  match consumeRoute r (route k r extra word par storage records analyze xs) with
  | some (.ok s, none) => some (project s)
  | _ => none

noncomputable def install (c : DriverEagerPopulation.Calls Obj) : DriverEagerPopulation.Calls Obj :=
  { c with select := select k r extra word par storage records analyze }

theorem selected (xs : List Obj) (gnu : r.ld_lld = false)
    (names : r.undefined.val = r.forced.val ++ extra) (plain : r.expressions = none)
    (regular : ∀ x ∈ xs, Ordinary (word x)) (bound : xs.length ≤ Std.U32.max) :
    ∃ s, consumeRoute r (route k r extra word par storage records analyze xs) =
        some (.ok s, none) ∧
      paths r s.live ∧ s.script_definitions.val = [] ∧
      project s = { live := allLive xs } ∧
      s.live.val.length = xs.length ∧
      ∀ i : Nat, s.live.val[i]? = xs[i]?.map (fun _ => true) := by
  obtain ⟨s, hit, rest⟩ := engine_exact k r par storage xs gnu plain bound
  refine ⟨s, ?_, rest⟩
  rw [scanned k r extra word par storage records analyze xs gnu names regular]
  simp only [consumeRoute, hit, DriverOnepassRoute.freshPlan]

/-- Discharge the select half of Ordinary.reports on the same occurrences. -/
theorem at_caller (c : DriverEagerPopulation.Calls Obj) (xs : List Obj) (gnu : r.ld_lld = false)
    (names : r.undefined.val = r.forced.val ++ extra) (plain : r.expressions = none)
    (regular : ∀ x ∈ xs, Ordinary (word x)) (bound : xs.length ≤ Std.U32.max) :
    (install k r extra word par storage records analyze c).select xs =
      some { live := allLive xs, whyRecords := [] } := by
  obtain ⟨s, run, _, _, fields, _⟩ :=
    selected k r extra word par storage records analyze xs gnu names plain regular bound
  simp only [install, select, run, fields]

/-- Exactly the remaining obligation in Ordinary.reports. There is no
assumption on the original selector and no assertion of writer success. -/
theorem reports_iff (c : DriverEagerPopulation.Calls Obj) (xs : List Obj) (gnu : r.ld_lld = false)
    (names : r.undefined.val = r.forced.val ++ extra) (plain : r.expressions = none)
    (regular : ∀ x ∈ xs, Ordinary (word x)) (bound : xs.length ≤ Std.U32.max) :
    let calls := install k r extra word par storage records analyze c
    (∃ why counts, calls.select xs = some { live := allLive xs, whyRecords := why } ∧
      calls.writeExtractionReports (allLive xs) why = some counts) ↔
    ∃ counts, c.writeExtractionReports (allLive xs) [] = some counts := by
  intro calls
  have ok : calls.select xs = some { live := allLive xs } :=
    at_caller k r extra word par storage records analyze c xs gnu names plain regular bound
  constructor
  · rintro ⟨why, counts, picked, wrote⟩
    rw [ok] at picked
    have eq : [] = why := congrArg DriverEagerPopulation.Selection.whyRecords (Option.some.inj picked)
    subst why
    exact ⟨counts, wrote⟩
  · rintro ⟨counts, wrote⟩
    exact ⟨[], counts, ok, wrote⟩

/-- Specialize the two-occurrence route theorem with the real engine
observation. Both positions survive even when a and b coincide. -/
theorem two (a b : Obj) (gnu : r.ld_lld = false)
    (names : r.undefined.val = r.forced.val ++ extra) (plain : r.expressions = none)
    (ha : Ordinary (word a)) (hb : Ordinary (word b)) :
    ∃ s, consumeRoute r (route k r extra word par storage records analyze [a,b]) =
        some (.ok s, none) ∧
      s.live.val = [true,true] ∧ project s = { live := [true,true] } ∧
      s.script_definitions.val = [] := by
  have pair := DriverOnepassRoute.two word par storage records analyze a b (options k r extra)
    gnu rfl ha hb (engine r) (fun s => s.live.val)
  have hit := pair.1
  have run := pair.2
  rw [hit] at run
  change consume (fun s : Selection => s.live.val) initial
      (engine r (gnuInputs par storage [a,b] (options k r extra) none)) =
    some (engine r (gnuInputs par storage [a,b] (options k r extra) none), none) at run
  obtain ⟨s, ok, _, scripts, fields, _⟩ :=
    engine_exact k r par storage [a,b] gnu plain (by simp; scalar_tac)
  rw [operands k r extra par storage [a,b] gnu names, ok] at run
  refine ⟨s, ?_, congrArg DriverEagerPopulation.Selection.live fields, fields, scripts⟩
  change route k r extra word par storage records analyze [a,b] =
    .engine true .scanned (gnuInputs par storage [a,b] (options k r extra) none) none at hit
  rw [operands k r extra par storage [a,b] gnu names] at hit
  rw [hit]
  simp only [consumeRoute, ok]
  exact run

#print axioms operands
#print axioms scanned
#print axioms selected
#print axioms at_caller
#print axioms reports_iff
#print axioms two
end LinkReference.Equivalence.DriverEagerSelected
