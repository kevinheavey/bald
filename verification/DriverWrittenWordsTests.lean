import DriverWrittenWords
import DriverStartupWordsTests

namespace SystemLink.Meaning.DriverWrittenWords.Tests
open DriverStaticProtection.Tests

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def bytes := image 0 6 8

/-- One mapped record, with its destination exactly filling the BSS load. -/
theorem nonempty : opened = .ok good.file ∧ good.view.kind = 2 ∧ good.view.interp = none ∧
    good.view.entries.length = 1 ∧
    (good.fillable && good.bindable && good.counted && good.answerable) = true := by
  have header := DriverStartupWords.Tests.bssHeader
  refine ⟨witness.1,header.1,header.2.1,witness.2.1,
    written (c := good) (b := bytes) (first := 0x4000e8) (stop := 0x400100) rfl witness.1 ?_⟩
  intro off mapped i hi
  exact fun _ => DriverStartupWords.Tests.bssRows off mapped i hi

private def blank (f : File) : Case :=
  { sample f with places := { startup := some (0x4000e8,0x4000e8) } }

theorem noRows : ∃ f, File.open bytes (blank f).places.startup = .ok f ∧
    ((blank f).fillable && (blank f).bindable && (blank f).counted && (blank f).answerable) = true := by
  have ok : (File.open bytes (some (0x4000e8,0x4000e8))).toOption.isSome = true := by decide +kernel
  cases h : File.open bytes (some (0x4000e8,0x4000e8)) with
  | error => rw [h] at ok; contradiction
  | ok f => exact ⟨f,h,empty (c := blank f) (first := 0x4000e8) rfl h⟩

private def checks (b : ByteArray) : Option (Bool × Bool × Bool × Bool) := do
  let c := sample (← (File.open b places.startup).toOption)
  return (c.fillable,c.bindable,c.counted,c.answerable)

-- Each damaged image still opens. One byte of r_info changes at a time.
theorem badIndex : checks (bytes.set! 244 1) = some (true,true,true,false) := by decide +kernel
theorem moduleAddend : checks (bytes.set! 240 16) = some (true,false,true,true) := by decide +kernel
theorem unknownCode : checks (bytes.set! 240 42) = some (true,true,true,false) := by decide +kernel
theorem readOnlyWord : checks (image 0 4 8) = some (false,true,true,true) := by decide +kernel
theorem truncatedWord : checks (image 0 6 7) = some (false,true,true,true) := by decide +kernel

#print axioms nonempty
#print axioms noRows
#print axioms badIndex
#print axioms moduleAddend
#print axioms unknownCode
#print axioms readOnlyWord
#print axioms truncatedWord
end SystemLink.Meaning.DriverWrittenWords.Tests
