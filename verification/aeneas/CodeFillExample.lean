import CodeFillRoutines
import ImageStageRoutinesExample

/-! `CodeFillRoutines.joined` for [a program](../ImageStageRoutinesExample.lean) whose `.init` has two pieces with a gap of 5 bytes between them. -/
open Aeneas Aeneas.Std Result
open SystemLink SystemLink.Meaning CodeFillRoutines
open SystemLink.Stages.RoutinesExample
namespace CodeFillExample
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem runs : ∃ f, File.open bytes places.startup = .ok f ∧ Case.routines ⟨program,places,f⟩ = true := by
  obtain ⟨f,opened,own,near⟩ := opens
  refine ⟨f,opened,joined (laid f) (fun i lt _ _ => there i lt) orderly ?_ (.inl rfl) (.inl rfl)⟩
  intro t mem ps are y my
  rcases List.mem_cons.mp mem with rfl | mem
  · obtain rfl := Option.some.inj ((pieces f).1.symm.trans are)
    obtain rfl : y = ((0,0x400078),(1,0x400080)) := by simpa using my
    have size : (Case.data ⟨program,places,f⟩ 0).size = 3 := by with_unfolding_all rfl
    dsimp only
    rw [size]
    refine ⟨123,?_,?_⟩
    · show f.view.offset f.bytes 0x40007b 5 = _
      rw [own]; exact near
    · show SystemLink.Meaning.Case.idle 5 ((List.range 5).map fun n => Relr.Elf.bytes f.bytes (123+n)) = true
      rw [own]; decide +kernel
  · obtain rfl := List.mem_singleton.mp mem
    obtain rfl := Option.some.inj ((pieces f).2.symm.trans are)
    cases my

/-- A gap of 13 bytes in `.init`, with any content and in LLD mode. -/
theorem gap : ∃ out : Slice Std.U8, (do
      let t ← bald_elf_code_fill.traps true (.from [46#u8,105#u8,110#u8,105#u8,116#u8] (by scalar_tac))
      bald_elf_code_fill.code_fill_for .X86_64 t (.from (List.replicate 13 0xcc#u8) (by simp; scalar_tac)) 7#u64) = ok out ∧ out.val.length = 13 ∧
    Case.idle 13 (out.val.map (·.val)) = true ∧ LinkObjects.StartupAudit.decode 13 (out.val.map (·.val)) = true := by
  obtain ⟨out,run,long,quiet⟩ := falls (title := .from [46#u8,105#u8,110#u8,105#u8,116#u8] (by scalar_tac)) (.inl (by simp)) true (.from (List.replicate 13 0xcc#u8) (by simp; scalar_tac)) 7#u64
  obtain ⟨out',run',long',reads⟩ := CodeFill.decodes .X86_64 (.inl rfl) (.from (List.replicate 13 0xcc#u8) (by simp; scalar_tac)) 7#u64
  have size : (.from (List.replicate 13 0xcc#u8) (by simp; scalar_tac) : Slice Std.U8).val.length = 13 := by simp
  rw [size] at long quiet long'
  have same := run
  rw [spared (.inl (by simp)) true,bind_ok] at same
  obtain rfl := Result.ok_injective (same.symm.trans run')
  rw [long'] at reads
  exact ⟨out,run,long,quiet,reads⟩

#print axioms runs
#print axioms gap
end CodeFillExample
