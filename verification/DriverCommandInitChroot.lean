import DriverCommandInitWords
import DriverCommandInitChrootMir

/-! Inactive path of the generated chroot prescan. The outer option is
reachability of the checked path, the inner one is the Rust root. -/
namespace DriverCommandInit.Chroot

theorem inactive (xs : List String) (h : xs.any marker = false) :
    prescan xs = some none := by
  simp [prescan, h, guard]

theorem pair_clear (strip : Bool) : prescan (pair strip) = some none := by
  apply inactive
  cases strip <;> decide +kernel

/-- A marked slice cannot take the exhausted-iterator shortcut. This
does not claim that every marked word would be interpreted as an option. -/
theorem active :
    prescan ["--chroot", "/root"] = none ∧
    prescan ["-chroot", "/root"] = none ∧
    prescan ["-z", "noexecstack", "--chroot=/root"] = none ∧
    prescan ["-o", "out", "-chroot=/root"] = none := by
  decide +kernel

#print axioms inactive
#print axioms pair_clear
#print axioms active
end DriverCommandInit.Chroot
