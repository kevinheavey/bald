import DriverProductionCommand

/-! Discharge the driver-specific argument-stage contract. The read
operation uses the translated GNU reader. In particular the lazy field
of this projection is correct on the raw BFD domain. -/
namespace LinkReference.Equivalence.DriverProductionCommand
open CoreLink (Files)
open DriverGnuDomain DriverStripParity CommandOptions
open SystemLink.Stages (Settings)
variable {σ : Type} [bald_args.Foreign σ]

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem agrees {disk : Files} {strip : Bool} {paths : List String} {b : Bald σ}
    (h : Domain disk (argv strip paths)) (c : Carries (scanned strip paths) b)
    {own f} (wanted : Settings.AskedFor inv disk (argv strip paths) own f) :
    Settings.AgreesFor inv (CommandAsked.asked b) own f := by
  obtain ⟨j,src,o,inputs,hands,opened,informed,rfl,x86⟩ := wanted
  cases hands with
  | intro _ _ parsed_ _ _ _ _ =>
    rw [parsed h] at parsed_
    cases parsed_
    have named : ∀ i ∈ (state strip paths).job.inputs, ∃ a, i = .input a := by
      intro i m
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp (show i ∈ paths.map item from m)
      exact ⟨_,rfl⟩
    constructor
    · obtain ⟨m,made⟩ := CommandAsked.opened_made named rfl rfl rfl opened
      obtain ⟨_,_,same⟩ := CommandAsked.settings_made rfl rfl rfl made
      obtain ⟨_,_,eq,_⟩ := CommandAsked.informed_made informed
      rw [eq,same]
      rfl
    · have plain : CommandPlain.Plain (scanned strip paths) :=
        ⟨fun _ => rfl,fun _ => rfl,by change ∀ t ∈ ([] : List _), _; simp,rfl,rfl,rfl⟩
      refine CommandAsked.agrees c plain (more := []) ⟨rfl,rfl⟩ ?_ named opened informed x86
      cases strip <;> rfl

/-- No extra size, spelling, or assumed settings premise on the domain. -/
theorem claim (d : CommandClaim.Driver σ) : Settings.ClaimFor inv (CommandAsked.read d) Domain where
  sound disk args own f x domain wanted seen := by
    obtain ⟨strip,paths,rfl,_⟩ := id domain
    obtain ⟨_,_,c,same,_⟩ := read d domain
    cases same.symm.trans seen
    exact agrees domain c wanted
  complete disk args p _ domain := by
    obtain ⟨strip,paths,rfl,_⟩ := id domain
    obtain ⟨_,_,_,same,_⟩ := read d domain
    rw [same]
    rfl

#print axioms agrees
#print axioms claim
end LinkReference.Equivalence.DriverProductionCommand
