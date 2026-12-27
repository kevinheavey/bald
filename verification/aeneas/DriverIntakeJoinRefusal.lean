import DriverIntakeJoinRun

/-! Carry the two local refusal sites to the full caller, retaining the
native error and the exact reached population. Neither case requires a
writer, a successful reference selection or a plain diagnostic. -/
namespace LinkReference.Equivalence.DriverIntakeJoin
open DriverProductionRoot DriverProductionObserve DriverDriveSites DriverGnuDomain
open DriverDriveMember (Workers ReadPair Leading)
open DriverFreshExits (argv)

set_option maxRecDepth 16384
attribute [local irreducible] callFull callExpanded DriverDriveImplicit.original DriverDriveMember.call

variable {τ : Type} [bald_output_apply_types.Foreign τ]
  {ε G P R D L C E H X : Type} {i : BaldStage.Inner}
  (s : Aux ε G) (view : G → View τ C E H X)
  (resolve : String → String) (display : ε → String)
  (r : Native (Bald.Types i τ) ε G P R D L)
  {src : Bald.Source τ} {x : BaldStage.Settings}
  {σ : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
  {state : DriverFreshExits.State}
  (layouts : bald_input_parse.Layouts σ)
  (tail : LinkRoutes.Calls (Bald.Types i τ))

local notation "joined" disk => project r (aux s view disk resolve display) disk
local notation "pre" => DriverDriveImplicit.install (DriverDriveMember.project s (raw view)) view
local notation "prepared" g:arg pop:arg =>
  DriverProductionObserve.Prepared (calls (Bald.front i src) tail) (r.settings g) (r.objects pop)

include layouts

theorem clash (miss : state.cache.bind Clash.files.read = none)
    (reads : ReadPair i src Clash.files x) (lead : Leading σ src Clash.files x)
    (workers : Workers r src Clash.files x (raw view))
    (flags : ∀ g, r.expand Clash.files argv = .ok g → DriverDriveImplicit.Fresh (view g))
    (ready : s.setup Clash.files argv = .ok ())
    (loaded : ∀ g, r.expand Clash.files argv = .ok g →
      ∃ pop, r.load g = .ok pop ∧ r.objects pop = (raw view g).map Raw.object)
    (binding : ∀ g pop, r.expand Clash.files argv = .ok g → r.load g = .ok pop →
      ∃ (p : prepared g pop) (e : ε), Gates r pop p ∧ r.bind pop = .error e) :
    ∃ g pop e, Entry (joined Clash.files) Clash.files argv g pop ∧
      r.bind pop = .error e ∧ (joined Clash.files).run Clash.files argv = .error e ∧
      callFull (leaves r (aux s view Clash.files resolve display) Clash.files argv) =
        some (.returned (.error e)) := by
  obtain ⟨g,pop,entry,_,ret,_⟩ := reached s view Clash.files resolve display r layouts
    (DriverUnifiedScope.inhabited .repeated) miss reads lead workers flags ready loaded
  obtain ⟨p,e,gates,bad⟩ := binding g pop entry.opened entry.loaded
  have err := DriverDriveRefusal.clash pre resolve display r (g := g) entry.loaded gates e bad
  have run : (joined Clash.files).run Clash.files argv = .error e := by
    rw [entry.run,entry.opened]
    exact err
  have finish : r.finish pop = .error e := entry.result.symm.trans run
  exact ⟨g,pop,e,entry,bad,run,by rw [ret,finish]⟩

theorem missing (miss : state.cache.bind MissingPair.files.read = none)
    (reads : ReadPair i src MissingPair.files x) (lead : Leading σ src MissingPair.files x)
    (workers : Workers r src MissingPair.files x (raw view))
    (flags : ∀ g, r.expand MissingPair.files argv = .ok g → DriverDriveImplicit.Fresh (view g))
    (ready : s.setup MissingPair.files argv = .ok ())
    (loaded : ∀ g, r.expand MissingPair.files argv = .ok g →
      ∃ pop, r.load g = .ok pop ∧ r.objects pop = (raw view g).map Raw.object)
    (diagnosis : ∀ g pop, r.expand MissingPair.files argv = .ok g → r.load g = .ok pop →
      ∃ (p : prepared g pop) (a : R) (e : ε), Gates r pop p ∧
        r.bind pop = .ok a ∧ r.diagnose pop a = .error e) :
    ∃ g pop a e, Entry (joined MissingPair.files) MissingPair.files argv g pop ∧
      r.bind pop = .ok a ∧ r.diagnose pop a = .error e ∧
      (joined MissingPair.files).run MissingPair.files argv = .error e ∧
      callFull (leaves r (aux s view MissingPair.files resolve display) MissingPair.files argv) =
        some (.returned (.error e)) := by
  obtain ⟨g,pop,entry,_,ret,_⟩ := reached s view MissingPair.files resolve display r layouts
    (DriverUnifiedScope.inhabited .renamed) miss reads lead workers flags ready loaded
  obtain ⟨p,a,e,gates,bound,bad⟩ := diagnosis g pop entry.opened entry.loaded
  have err := DriverDriveRefusal.missing pre resolve display r (g := g) entry.loaded gates a bound e bad
  have run : (joined MissingPair.files).run MissingPair.files argv = .error e := by
    rw [entry.run,entry.opened]
    exact err
  have finish : r.finish pop = .error e := entry.result.symm.trans run
  exact ⟨g,pop,a,e,entry,bound,bad,run,by rw [ret,finish]⟩

#print axioms clash
#print axioms missing
end LinkReference.Equivalence.DriverIntakeJoin
