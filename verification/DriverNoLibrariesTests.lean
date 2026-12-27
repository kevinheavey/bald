import DriverNoLibrariesInputs
import SystemExampleOpened
import SystemImportFiles

/-! Exercise the proof on an actual two-object static link and on a GNU
shared library supplied with a misleading file name. -/
namespace DriverNoLibraries.Tests
open LinkReference LinkShared LinkShared.Run SystemExample
set_option maxRecDepth 100000

theorem regular : Regular files src.files := by
  rw [named]
  intro arg mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨_,_,first,a,rfl,rfl,by decide +kernel,read_a⟩
  · exact ⟨_,_,second,b,rfl,rfl,by decide +kernel,read_b⟩

/-- The stage premises really hold together with a successful open. -/
theorem twoObjects : SystemLink.Resolved.shareds inputs = [] ∧ 2 ≤ inputs.length := by
  have ok := opens
  rw [LinkEvaluate.go_is] at ok
  have result := regular.opened (j := j1) (by kernel_rfl) (by kernel_rfl) ok
  rw [named] at result
  exact result

theorem rejectsDisguised :
    ¬ Regular {read := fun _ => some SystemImport.library} [.file "a.o" {}] := by
  intro reg
  have kind := (reg.header (path := "a.o") (b := SystemImport.library) ⟨⟨{},by simp⟩,rfl⟩).2
  have dyn : (Relr.Elf.Format.of SystemImport.library).number SystemImport.library 16 2 = 3 := by decide +kernel
  rw [dyn] at kind
  contradiction

end DriverNoLibraries.Tests
