import DriverNoLibChoice
import DriverGnuDomainPositive
import SystemImportRead

/-! The fixed-address GNU command with a PC32 use in a.o of f in b.o. -/
namespace DriverNoLibChoice.Tests
open LinkReference LinkReference.Equivalence
open DriverRouteEvidence.Witness (args j1 src o1)
open DriverPositiveExample.PC
open SystemLink.Stages DriverNoLibraries
set_option maxRecDepth 100000

theorem regular : Regular files src.files := by
  rw [named]
  intro arg mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨_,_,first,a,rfl,rfl,by decide +kernel,read_a⟩
  · exact ⟨_,_,LinkShared.second,SystemExample.b,rfl,rfl,by decide +kernel,SystemExample.read_b⟩

/-- Leave every other observation to the caller. -/
noncomputable def report (c : Chosen) : Chosen :=
  fromReader files src c

theorem positive (c : Chosen) (extra : List SystemLink.Meaning.Section) :
    DriverGnuDomain.Domain files args ∧
    AsksSystemFor (.driver "ld.bfd") files args program ∧
    referenceFor (.driver "ld.bfd") files args = some own ∧ ¬ Excused program ∧
    o1.static = true ∧ inputs.length = 2 ∧
    program.link.source.libraries = #[] ∧ (report c).libraries = [] ∧
    (report c).sameLibraries (program.grown extra) = true ∧
    LibraryRow (report c) (program.grown extra) := by
  obtain ⟨member,asked,success,required⟩ := DriverGnuDomain.positive
  have opened := opens
  have run := DriverPositiveExample.PC.programs
  rw [LinkEvaluate.go_is] at opened run
  exact ⟨member,asked,success,required,by kernel_rfl,rfl,
    correspondence regular (j := j1) (by kernel_rfl) (by kernel_rfl) opened
      (by kernel_rfl) (by kernel_rfl) run c extra⟩

/-- Adding even one load breaks the library condition on this same program. -/
theorem spurious (c : Chosen) (name : String) :
    ¬ LibraryRow {c with libraries := [name]} program := by
  have empty := (positive c []).2.2.2.2.2.2.1
  rw [row_iff,exactLoads empty]
  simp

/-- Exercise the other branch of the probe with GNU ld's actual DSO. -/
theorem realLibrary :
    probe SystemImport.files (.file "l.so" {}) = some SystemImport.shared.soname := by
  -- Reduce the binds before instantiating the reader with the real DSO.
  suffices ∀ (disk : CoreLink.Files) (b : ByteArray) (lib : SystemLink.SharedFile),
      disk.read "l.so" = some b → SystemLink.SharedFile.read "l.so" "l.so" b = .ok lib →
      probe disk (.file "l.so" {}) = some lib.soname from
    this _ _ _ rfl SystemImport.reads_library
  intro disk b lib read decoded
  simp only [probe,read,Option.bind_eq_bind,Option.bind_some,
    show SystemLink.named "l.so" = "l.so" from rfl,decoded]
  rfl

#print axioms selected
#print axioms unread
#print axioms programChoice
#print axioms correspondence
#print axioms row_iff_read
#print axioms positive
#print axioms spurious
#print axioms realLibrary

end DriverNoLibChoice.Tests
