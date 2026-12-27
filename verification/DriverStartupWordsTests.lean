import DriverStartupWords
import DriverStaticProtectionTests

namespace SystemLink.Meaning.DriverStartupWords.Tests
open DriverStaticProtection.Tests

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def bytes := image 0 6 8
private theorem second : 1 < (Short.loads bytes).length := by decide +kernel
private theorem mapped : Relr.Mapping.mapRange ((Short.headers bytes).map Short.Header.segment)
    bytes.size 0x4000e8 (0x400100-0x4000e8) = some 232 := by decide +kernel

/-- The written-word check uses the same mapped row, including its full r_info. -/
theorem bssRows : Rows (image 0 6 8) 0x4000e8 0x400100 := by
  intro off h i lt
  cases h.symm.trans mapped
  change i < 1 at lt
  have : i = 0 := by omega
  subst i
  exact ⟨by decide +kernel,_,List.getElem_mem second,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

/-- Check all three projections of the opened file in one kernel reduction. -/
theorem bssHeader : good.view.kind = 2 ∧ good.view.interp = none ∧
    Relr.Mapping.mapRange good.view.segments (image 0 6 8).size 0x4000e8
      (0x400100-0x4000e8) = some 232 := by decide +kernel

/-- One nonzero resolver address and an eight-byte destination entirely in BSS.
Only the open equality is used from the existing protection witness. -/
theorem bss : good.view.entries = [⟨0x401000,37,0,0x400100⟩] ∧
    good.applied = true ∧ (good.fillable && good.bindable && good.counted && good.answerable) = true := by
  obtain ⟨d,_,applied,words⟩ := contents (c := good) rfl (by decide) witness.1
    (by simp only [good,sample,places,Std.HashMap.getElem?_insert]; simp)
    (by simp [good,sample,places]) bssRows
  obtain ⟨off,pos,entries⟩ := d.location
  cases pos.symm.trans bssHeader.2.2
  exact ⟨entries.trans (by decide +kernel),applied,words⟩

private def checks (b : ByteArray) (w : Places) : Option (Bool × Bool) := do
  let c := { sample (← (File.open b w.startup).toOption) with places := w }
  return (c.applied,c.fillable && c.bindable && c.counted && c.answerable)

-- Move just the end symbol. The table still opens at the original bounds.
#guard checks bytes { places with edge := places.edge.insert "__rela_iplt_end" 0x4000ff } == some (false,true)

-- R_X86_64_RELATIVE still writes a word, but fixed startup cannot apply it.
#guard checks (bytes.set! 240 8) places == some (false,true)

-- Preserve the low type bits and change only the symbol index.
#guard checks (bytes.set! 244 1) places == some (true,false)

-- Independently truncate the destination and remove write permission.
#guard checks (image 0 6 7) places == some (true,false)
#guard checks (image 0 4 8) places == some (true,false)

#print axioms bss
end SystemLink.Meaning.DriverStartupWords.Tests
