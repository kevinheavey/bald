import DriverDriveRefusal
import DriverUnifiedScope

namespace LinkReference.Equivalence.DriverDriveRefusal
open CoreLink (Files)
open DriverUnifiedScope DriverProductionObserve DriverProductionRoot DriverGnuDomain
open DriverFreshExits (argv)
open LinkRoutes (Types Calls)

set_option maxRecDepth 8192

/-- The scope fixes *all* readable paths. regular gives an in-bounds
zero at EI_OSABI even for contradictory inputs. -/
theorem ordinary {fs : Files} (h : Scope fs DriverFreshExits.argv) : Binary fs := by
  obtain ⟨_,a,mem,rfl⟩ := h
  have good : regular a = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact caller
    · exact callee
    · exact MissingPair.regularFirst
  intro path b read
  change (if path = "a.o" then some a else
    if path = "b.o" then some LinkShared.second else none) = some b at read
  split at read
  · cases Option.some.inj read
    exact regularZero good
  split at read
  · cases Option.some.inj read
    exact regularZero callee
  contradiction

variable {T : Types} {ε G P R D L : Type}
variable (s : DriverDriveSites.Aux ε G) (resolve : String → String) (display : ε → String)
variable (r : Native T ε G P R D L) {g : G} {pop : P}
variable {front : Front T} {tail : Calls T}
  {p : DriverProductionObserve.Prepared (calls front tail) (r.settings g) (r.objects pop)}

/-- The two local finish equations come from the existing Gates.
No premise on the final error, its rendered text or the rewriting leaf. -/
theorem clash (loaded : r.load g = .ok pop) (gates : Gates r pop p)
    (e : ε) (failed : r.bind pop = .error e) :
    (DriverDriveSites.project r (install s Clash.files resolve display) Clash.files).expanded g =
      .error e := by
  rw [expandedSite s Clash.files resolve display r (ordinary (DriverUnifiedScope.inhabited .repeated)),loaded]
  change r.finish pop = _
  rw [gates.finish,failed]
  rfl

theorem missing (loaded : r.load g = .ok pop) (gates : Gates r pop p)
    (a : R) (bound : r.bind pop = .ok a) (e : ε) (failed : r.diagnose pop a = .error e) :
    (DriverDriveSites.project r (install s MissingPair.files resolve display)
      MissingPair.files).expanded g = .error e := by
  rw [expandedSite s MissingPair.files resolve display r (ordinary (DriverUnifiedScope.inhabited .renamed)),loaded]
  change r.finish pop = _
  rw [gates.finish,bound]
  change r.bound pop a = _
  rw [gates.bound a bound,failed]
  rfl

#print axioms ordinary
#print axioms clash
#print axioms missing
end LinkReference.Equivalence.DriverDriveRefusal
