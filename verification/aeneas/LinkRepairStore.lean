import ElfReplaceReloc.Funs
import RelrOctets
import LinkRepairMir

open Aeneas Aeneas.Std Result bald_elf_replace_reloc
open LinkLayout Relr.Store

namespace LinkRepair.Extracted

abbrev Buffer := Slice Std.U8
abbrev Rust (T : Type) := core.result.Result T String
abbrev Reply := Rust (Option bald_elf_replace_reloc.Dynamic) × Buffer

theorem returns {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

set_option maxRecDepth 4096 in
private theorem boundsMessage :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from
      (toStr "a relocation is outside its section") = ok "a relocation is outside its section" := by
  unfold alloc.string.String.Insts.CoreConvertFromShared0Str.from
  generalize he : String.fromUTF8? _ = out
  have h : out = some "a relocation is outside its section" := by rw [← he]; decide +kernel
  rw [h]

-- Both stores take a mutable suffix and then its first complete chunk.
-- Discharge the length tests and run the generated backward functions.
local macro "proveStore " s:ident i:ident w:num : tactic =>
  `(tactic| (
    simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeFromUsizeSlice.get_mut]
    split
    · by_cases enough : ($i).val + $w ≤ ($s).val.length
      · have h : $w ≤ ($s).val.length - ($i).val := by omega
        have h' : $w + (($s).val.length - (($i).val + $w)) = ($s).val.length - ($i).val := by omega
        simp [enough, h, h', core.option.Option.and_then_mut, core.ops.function.LendingSlice.call_once,
          core.slice.Slice.first_chunk_mut, Slice.drop, Slice.length,
          core.option.Option.ok_or_mut, core.result.Result.Insts.CoreOpsTry.branch_mut,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, lift]
      · have h : ¬ $w ≤ ($s).val.length - ($i).val := by omega
        simp [enough, h, core.option.Option.and_then_mut, core.ops.function.LendingSlice.call_once,
          core.slice.Slice.first_chunk_mut, Slice.drop, Slice.length,
          core.option.Option.ok_or_mut, core.result.Result.Insts.CoreOpsTry.branch_mut,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, boundsMessage, lift]
    · simp [core.option.Option.and_then_mut, core.option.Option.ok_or_mut,
        core.result.Result.Insts.CoreOpsTry.branch_mut,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, boundsMessage, lift]
      simp only [Slice.length] at *
      omega))

theorem narrow (s : Buffer) (i : Std.Usize) (x : Std.U32) :
    write32 s i x ⦃ r t =>
      if i.val + 4 ≤ s.val.length then
        r = .Ok () ∧ t.val = s.val.take i.val ++
          (core.num.U32.to_le_bytes x).val ++ s.val.drop (i.val + 4)
      else r = .Err "a relocation is outside its section" ∧ t = s ⦄ := by
  unfold write32
  proveStore s i 4

theorem wide (s : Buffer) (i : Std.Usize) (x : Std.U64) :
    write64 s i x ⦃ r t =>
      if i.val + 8 ≤ s.val.length then
        r = .Ok () ∧ t.val = s.val.take i.val ++
          (core.num.U64.to_le_bytes x).val ++ s.val.drop (i.val + 8)
      else r = .Err "a relocation is outside its section" ∧ t = s ⦄ := by
  unfold write64
  proveStore s i 8

end LinkRepair.Extracted
