import DriverCommandInitSlashMir

/-! The BFD spelling takes the native syntax arm. Every other flag
and every pending value is inherited from the derived defaults. -/
namespace DriverCommandInit.Slash

def defaults : Flags :=
  ⟨.Native, false, false, false, false, false, false,
    ⟨false, none, none, none, none, none, none, false, false, none⟩⟩

theorem bfd_flavor : flavor (some "ld.bfd") = some none := by decide

theorem bfd : forProgram (some "ld.bfd") = some defaults := by decide

#print axioms bfd_flavor
#print axioms bfd

end DriverCommandInit.Slash
