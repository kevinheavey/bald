import DriverNoResolversTests
import StartupTable

/-! `StartupTable.delivers` for a small static program with one indirect function, whose resolver the startup code calls. -/
namespace StartupTableExample
open SystemLink SystemLink.Meaning SystemLink.Meaning.DriverNoResolvers.Tests
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem second : 1 < (Short.loads image).length := by decide +kernel

theorem resolver : ∃ f, File.open image (places target).startup = .ok f ∧
    let c : Case := ⟨program 10,places target,f⟩
    c.view.entries = [row] ∧ c.applied = true ∧ (c.fillable && c.bindable && c.counted && c.answerable) = true ∧ c.resolvers = true := by
  have ok : (match File.open image (places target).startup with
    | .error _ => false
    | .ok f => Relr.Mapping.mapRange f.view.segments image.size first 24 == some 176) = true := by decide +kernel
  split at ok
  case h_1 => cases ok
  rename_i f opened
  have lo : (places target).edge["__rela_iplt_start"]? = some first := by
    simp only [places,Std.HashMap.getElem?_insert]
    simp
  have own : f.bytes = image := by
    unfold File.open at opened
    split at opened
    · exact congrArg File.bytes (Except.ok.inj opened).symm
    · cases opened
  refine ⟨f,opened,StartupTable.delivers (c := ⟨program 10,places target,f⟩) (first := first) (n := 1) (p := 176) (site := fun _ => row.site) (resolver := fun _ => target)
    (by decide) rfl (by rw [show Case.bytes ⟨program 10,places target,f⟩ = image from own]; exact opened) lo (by simp [places]; rfl)
    (by rw [show Case.bytes ⟨program 10,places target,f⟩ = image from own]; exact beq_iff_eq.mp ok) ?_⟩
  have bytes : Case.bytes ⟨program 10,places target,f⟩ = image := own
  refine ⟨fun k lt => ?_,fun k lt => ?_,fun k lt => ?_,fun _ _ => ⟨0,1,0,1,0,Nat.zero_lt_one,Nat.one_lt_two,by with_unfolding_all rfl,by with_unfolding_all rfl,?_⟩,fun _ _ => ?_⟩
  · obtain rfl : k = 0 := by omega
    rw [bytes]; decide +kernel
  · obtain rfl : k = 0 := by omega
    rw [bytes]; decide +kernel
  · obtain rfl : k = 0 := by omega
    rw [bytes]; decide +kernel
  · change ((places target).base[(0,1)]?).map (·+0) = some target
    simp [places]
  · rw [bytes]
    exact ⟨_,List.getElem_mem second,by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms resolver
end StartupTableExample
