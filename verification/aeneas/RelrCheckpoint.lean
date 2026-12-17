import RelrRestart

/-! A retained header certificate from the history proof is enough.
No need to validate the modified dynamic table or payload again. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open Reader decode RustDecode

private theorem headersFit (s : Slice Std.U8)
    (safe : ReaderSpec.Safe s.val.length (file s)) : HeaderRoom s := by
  have h := safe.header
  refine ⟨h, ?_⟩
  rw [phoff, phnum, fieldEq s 32 8 (by omega), fieldEq s 56 2 (by omega)]
  exact safe.array

private theorem directoryFits (s : Slice Std.U8)
    (safe : ReaderSpec.Safe s.val.length (file s)) : DirectoryRoom s (programs s) := by
  have h := safe.dynamic
  have pred : (fun x : Mapping.Segment => decide (x.kind = 2)) ∘ project =
      (fun x : Segment => decide (x.kind = 2#u32)) := by
    funext x
    simp [project, show x.kind.val = 2 ↔ x.kind = 2#u32 by scalar_tac]
  rw [← programEq s (headersFit s safe), List.find?_map, pred] at h
  intro x hx
  exact h (project x) (by change firstDynamic (programs s) = some x at hx; unfold firstDynamic at hx; rw [hx]; rfl)

private theorem loadsFit (s : Slice Std.U8) (safe : ReaderSpec.Safe s.val.length (file s)) :
    FileOffsets (imageFromBytes s).parsed.elf := by
  have ph := headersFit s safe
  have h := safe.loads
  have small := safe.small
  rw [← programEq s ph] at h
  have packed : (Reader.pack (programs s)).val = programs s := by
    obtain ⟨_, v, _, eq⟩ := WP.spec_exists (readHeaders s ph)
    rw [← eq, repack]
  simp only [FileOffsets, imageFromBytes, packed]
  intro x hx load
  have good := List.all_eq_true.mp h (project x) (List.mem_map_of_mem hx)
  simp [project, load, Mapping.well] at good
  omega

private theorem windowSize (s t : Slice Std.U8) (p n : Nat) (h : Reader.window s p n = some t) :
    t.val.length ≤ s.val.length := by
  unfold Reader.window at h
  split at h
  · cases h
    simp only [Slice.from_val, List.length_take, List.length_drop]
    omega
  · contradiction

theorem checkpointReady (s : Slice Std.U8) (safe : ReaderSpec.Safe s.val.length (file s))
    (budget : peak (s.val.length / 8) ≤ Std.Usize.max) : Ready s := by
  refine ⟨safe.small, headersFit s safe, directoryFits s safe, loadsFit s safe, ?_⟩
  intro tags addr size _ t ht
  unfold payload at ht
  simp only [Option.mem_def] at ht
  cases eq : fileOffset (imageFromBytes s).parsed.elf addr <;> rw [eq] at ht
  · contradiction
  rename_i p
  have bound := windowSize s t p size.val ht
  unfold peak at *
  split at budget <;> split <;> omega

/-- Use the exact file-size and byte-function interface of restart_from_bytes. -/
theorem checkpointTable (s : Slice Std.U8) (safe : ReaderSpec.Safe s.val.length (file s))
    (budget : peak (s.val.length / 8) ≤ Std.Usize.max) :
    reopen s ⦃ r => ∃ image, r = some image ∧
      decode.table image ⦃ t =>
        observation (describe t) = ReaderSpec.table s.val.length (file s) ⦄ ⦄ :=
  restartTable s (checkpointReady s safe budget)

#print axioms checkpointTable
end Relr.Extracted
