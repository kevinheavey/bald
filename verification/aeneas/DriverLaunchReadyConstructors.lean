import DriverLaunchReadyMir

namespace DriverLaunchReady
set_option maxRecDepth 6000

/-- Check the observed PE slot and all four defaults before erasing the payloads. -/
theorem constructors :
    Mir.file = "" ∧ Mir.text = [] ∧ Mir.names = [] ∧ Mir.enabled = true ∧
    Mir.pe[15]?.join = some false ∧ Mir.pe[104]?.join = some false ∧
    Mir.slot = 105 ∧ Mir.pe[Mir.slot]?.join = some false ∧ Mir.deferred = [] := by
  decide +kernel

#print axioms constructors
end DriverLaunchReady
