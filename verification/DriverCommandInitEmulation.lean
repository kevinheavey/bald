import DriverCommandInitWords
import DriverCommandInitEmulationMir

/-! Neither spelling of the direct pair has a word beginning with -m.
Even a candidate at the far end of the scan needs the rest of the GNU
option grammar, which is outside this path. -/
namespace DriverCommandInit

theorem emulation_pair (strip : Bool) : emulation (pair strip) = some true := by
  cases strip <;> decide +kernel

#print axioms emulation_pair

theorem emulation_candidate (strip : Bool) :
    emulation ("-m" :: pair strip) = none ∧ emulation (pair strip ++ ["-melf_x86_64"]) = none := by
  cases strip <;> decide +kernel

#print axioms emulation_candidate

theorem emulation_configured (strip : Bool) (value : String) :
    prescan (pair strip) (some value) = none := by
  unfold prescan
  cases emulationOption (pair strip) <;> simp [guard]

#print axioms emulation_configured

end DriverCommandInit
