import DriverProtectPairCore
import DriverPositiveExampleView

/-! The two GNU objects resolve one PC32 field across files. Read the
permissions from the same ELF bytes written and opened by the example. -/
namespace LinkReference.Equivalence.DriverPositiveExample.PC
open SystemLink.Meaning DriverProtectPair

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

theorem openedPair : File.open own case.places.startup = .ok case.file := by
  rw [← file_is,show case.places.startup = image.startup by decide_cbv]
  exact opensFile

/-- All the program headers, including the non-executable stack. -/
theorem headers : DriverLoadAlign.rows own =
    [(⟨1,0,0x400000,288,288⟩,4,4096),
     (⟨1,4096,0x401000,9,9⟩,5,4096),
     (⟨1,8192,0x402000,2,2⟩,6,4096),
     (⟨0x6474e551,0,0,0,0⟩,6,16)] := by
  rw [← (DriverLoadAlign.opened openedPair).1]
  decide_cbv

theorem permissions : wx (DriverLoadAlign.rows own) = true := by
  rw [headers]
  decide

theorem access : case.view.access = DriverLoadAlign.rows own :=
  (DriverLoadAlign.opened openedPair).1

theorem protection :
    case.guarded = true ∧ case.applied = true ∧ case.fillable = true ∧
    ∀ a n, case.file.still a n = true := by
  apply startup (p := 0) openedPair
  · decide_cbv
  · decide_cbv
  · decide_cbv
  · decide_cbv
  · decide_cbv
  · rw [headers]; simp

/-- The entry instruction, its displacement, the return and the
cross-file target all lie in the same immutable executable load. -/
theorem code :
    case.home (0,1) 0 = some 0x401000 ∧ case.home (1,1) 0 = some 0x401008 ∧
    case.number 0x401003 4 = some 1 ∧ case.leads 0x401003 = some 0x401008 ∧
    case.constant 0x401000 9 5 = true ∧
    ∀ a n, 0x401000 ≤ a → a+n ≤ 0x401009 → case.writable a n = false := by
  have rx : case.view.allows 5 0x401000 9 = true := by
    rw [SystemLink.View.allows,access,headers]; decide
  have calm := locked openedPair permissions rx
  refine ⟨by decide_cbv,by decide_cbv,by decide_cbv,by decide_cbv,?_,?_⟩
  · simp [Case.constant,rx,calm,protection.2.2.2]
  · exact fun _ _ lo hi => Case.writable_part calm lo hi

/-- Each input contributes one writable byte. No address on their
page admits an instruction fetch. -/
theorem dataPage :
    case.home (0,3) 0 = some 0x402000 ∧ case.home (1,2) 0 = some 0x402001 ∧
    case.view.allows 6 0x402000 2 = true ∧ case.writable 0x402000 2 = true ∧
    ∀ pc, 0x402000 ≤ pc → pc < 0x403000 → case.view.allows 1 pc 1 = false := by
  have rwData : case.view.allows 6 0x402000 2 = true := by
    rw [SystemLink.View.allows,access,headers]; decide
  have ok : wx case.view.access = true := by
    rw [access]
    exact permissions
  refine ⟨by decide_cbv,by decide_cbv,rwData,by decide_cbv,?_⟩
  intro pc lo hi
  exact nx (k := 0) ok rwData (by decide) (by omega)

#print axioms code
#print axioms dataPage
#print axioms protection
end LinkReference.Equivalence.DriverPositiveExample.PC
