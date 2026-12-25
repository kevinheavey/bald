import CommandComplete
import CommandDriver
import LinkArchiveAsks

/-! The theorems about whole links hold for a real command, `ld -static -o out c.o lib.a` of `LinkArchive`: every condition holds together,
so `CommandClaim.whole` says something. -/
open Aeneas LinkReference
open CommandClaim
namespace CommandApplied

theorem small : ∀ p b, LinkArchive.files.read p = some b → p.utf8ByteSize ≤ 5 ∧ b.size ≤ 540 := by
  intro p b found
  have read : (if p = "c.o" then some LinkArchive.obj else if p = "lib.a" then some LinkArchive.lib else none) = some b := by
    rw [LinkArchive.obj_is,LinkArchive.lib_is]
    exact found
  by_cases one : p = "c.o"
  · rw [ite_eq_left one] at read
    rw [one,← Option.some.inj read,LinkArchive.obj_size]
    decide +kernel
  · rw [ite_eq_right one] at read
    by_cases two : p = "lib.a"
    · rw [ite_eq_left two] at read
      rw [two,← Option.some.inj read,LinkArchive.lib_size]
      decide +kernel
    · rw [ite_eq_right two] at read
      cases read

theorem sized : BaldStage.Sized LinkArchive.files LinkArchive.args where
  disk p b found := ⟨(small p b found).1.trans (by decide),(small p b found).2.trans (by scalar_tac)⟩
  scripts q src found _ := by
    have := (small q _ found).2
    change src.toByteArray.size ≤ _
    omega
  command words e := by
    cases LinkArchive.words_.symm.trans e
    have all : (["-static","-o","out","c.o","lib.a"].map fun w => 2 + w.utf8ByteSize).sum ≤ 2^16 := by decide +kernel
    exact ⟨by simp only [List.length]; scalar_tac,all.trans (by scalar_tac),by decide +kernel⟩

/-- Stages of which only the parser is Bald's. The others refuse every link. -/
noncomputable def stages {σ : Type} [bald_args.Foreign σ] {ρ : Type} [bald_output_apply_types.Foreign ρ] (d : Driver σ) : BaldStage.Stages ρ where
  look := ⟨fun _ => 0,fun _ => 0⟩
  arguments := CommandClaim.arguments d
  extract _ _ _ := none
  parse _ := none
  bind _ _ := none
  live _ _ _ := none
  scan _ := none
  unwind _ := none
  arrange _ _ _ := none
  assign _ _ := none
  extent _ _ _ := none
  apply _ _ _ _ := none
  rewrite _ _ _ _ := none
  headers _ _ _ _ := none
  identify _ _ := none

/-- For some driver, Bald's parser returns the options and inputs of this link, and they are those of the Lean linker. -/
theorem claimed : ∃ (d : Driver Unit) (p : _), arguments d LinkArchive.files LinkArchive.args = some p ∧
    BaldStage.Arguments LinkArchive.files LinkArchive.args p.1 p.2 := by
  obtain ⟨d⟩ := CommandDriver.driver_possible
  exact ⟨d,claim d LinkArchive.asks sized (CommandComplete.all_handled sized LinkArchive.asks)⟩

/-- The same from `ArgumentsClaim`, which holds for stages with this parser. -/
theorem applied {ρ : Type} [bald_output_apply_types.Foreign ρ] : ∃ (s : BaldStage.Stages ρ) (p : _), BaldStage.ArgumentsClaim s ∧
    s.arguments LinkArchive.files LinkArchive.args = some p ∧ BaldStage.Arguments LinkArchive.files LinkArchive.args p.1 p.2 := by
  obtain ⟨d,p,run,_⟩ := claimed
  have whole := CommandComplete.arguments_claim d (stages (ρ := ρ) d) rfl
  exact ⟨stages d,p,whole,run,whole.sound _ _ _ _ _ sized LinkArchive.asks run⟩

#print axioms claimed
#print axioms applied
end CommandApplied
