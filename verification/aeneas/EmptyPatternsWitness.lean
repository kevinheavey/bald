import EmptyPatternsAsked
import CommandWitness

namespace EmptyPatterns
open CommandWitness
open SystemLink.Stages (Settings)

set_option maxRecDepth 100000 in
/-- The same translated parse and opened ELF object witness both obligations. -/
theorem witnessed : ∃ (d : CommandClaim.Driver Unit) (own : SystemLink.Options) (f : LinkFinish.Options) (s : Settings),
    Settings.Asked disk command own f ∧ read d disk command = some s ∧
    s.Agrees own f ∧ Empty own ∧ s.Patterns own := by
  obtain ⟨d,own,f,s,asked,run,agrees⟩ := CommandWitness.witnessed
  have clean : accepts .gnu disk command = true := by decide +kernel
  have kept : read d disk command = some s := by rw [read, ite_eq_left clean, run]
  exact ⟨d,own,f,s,asked,kept,agrees,asked_empty clean asked,(claim d).sound _ _ _ _ _ asked kept⟩

#print axioms witnessed
end EmptyPatterns
