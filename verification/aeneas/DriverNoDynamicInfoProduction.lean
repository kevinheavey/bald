import DriverNoDynamicInfoRoute
import DriverNoDynamicInfoScan
import DriverNoDynamicInfoBorrows

/-! Composition at the driver boundary. We observe successful normal
regions, with correspondence of the scalar inputs, the x86 scan ranges
and the per-file vectors passed to collection. In particular the ranges
must cover the work, with no extra demands from retries, other machines
or EH dispatch. Iterator and Option calls have their usual meanings.
See the projection modules for the checked MIR sites and the limitations
on effects between observations. -/
open Aeneas Aeneas.Std bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverNoDynamicInfo
open Scan.Static bald_reloc_scan_loop SystemLink.Meaning DriverGnuDomain
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {σ : Type} [Foreign σ] [Calls σ]

/-- The outer option restricts the observation to the fast branch. Its
payload is the discriminant projection of Layout.dynamic.info. -/
def projected (p : Selection) (j : Command.Job) (ds : List demands.Demands)
    (binding : α → Bool) (supplied empty : Bool) (keep : List (String × Bool) → Bool) :
    Option (Option Unit) := do
  let auth ← authInputs ds (2^18) binding
  layoutInfo (fast (switches p.options.kind j.loading supplied empty keep)
    p.link.source.libraries.size auth.1 auth.2)

theorem compose (rs : List (Ranges σ)) (rows : ∀ r ∈ rs, eligible r)
    (p : Selection) (j : Command.Job)
    (decisionAt : ∀ supplied empty keep, fast (switches p.options.kind j.loading supplied empty keep)
      p.link.source.libraries.size false false = some true) :
    ∃ ds, List.Forall₂ ran rs ds ∧ Silent ds ∧
      ∀ (binding : α → Bool) supplied empty keep,
        projected p j ds binding supplied empty keep = some none ∧
        ∀ iplt interp, dynamicGuard (projected p j ds binding supplied empty keep) iplt interp =
          some (iplt || interp) := by
  obtain ⟨ds,runs,quiet⟩ := scan rs rows
  refine ⟨ds,runs,quiet,?_⟩
  intro binding supplied empty keep
  have eq : projected p j ds binding supplied empty keep = some none := by
    unfold projected
    rw [quiet.inputs _ (by decide) binding]
    exact (congrArg layoutInfo (decisionAt supplied empty keep)).trans projection
  rw [eq]
  exact ⟨rfl,remaining⟩

/-- Original GNU domain, independently of the additional -z norelro
condition on DriverAddressPass.Command. In particular, neither the kind
nor the absence of libraries or export requests is supplied separately. -/
theorem gnu {disk : CoreLink.Files} {args : List String} {p : Selection}
    (domain : Domain disk args) (ask : AsksSystemFor inv disk args p)
    (rs : List (Ranges σ)) (rows : ∀ r ∈ rs, eligible r)
    (count : rs.length = p.link.source.files.size) :
    p.options.machine = .x86 ∧ p.link.source.libraries = #[] ∧
    ∃ s : Command.State, ∃ ds, (inv.interpret args : CoreLink.Snapshot _) = pure s ∧
      s.job.fixed = true ∧ List.Forall₂ ran rs ds ∧ ds.length = p.link.source.files.size ∧
      ∀ (binding : α → Bool) supplied empty keep,
        projected p s.job ds binding supplied empty keep = some none ∧
        ∀ iplt interp, dynamicGuard (projected p s.job ds binding supplied empty keep) iplt interp =
          some (iplt || interp) := by
  obtain ⟨machine,libs,s,parse,fixed,flags⟩ := raw domain ask
  obtain ⟨ds,runs,_,info⟩ := compose (α := α) rs rows p s.job flags
  exact ⟨machine,libs,s,ds,parse,fixed,runs,runs.length_eq.symm.trans count,info⟩

#print axioms compose
#print axioms gnu
end LinkReference.Equivalence.DriverNoDynamicInfo
