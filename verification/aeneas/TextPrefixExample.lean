import KeptText
import KeptHint

/-! `.text.hot.x` with and without `-z keep-text-section-prefix`. -/
open Aeneas Aeneas.Std Result bald_section_hints
namespace TextPrefixExample
open KeptText

/-- `.text.hot.x` -/
def hot : Slice Std.U8 := .from [46#u8,116#u8,101#u8,120#u8,116#u8,46#u8,104#u8,111#u8,116#u8,46#u8,120#u8] (by simp; scalar_tac)
def tail : Option Bytes := some [104#u8,111#u8,116#u8,46#u8,120#u8]
def header : bald_elf_abi.Shdr := ⟨0#u32,1#u32,6#u64,0#u64,0#u64,8#u64,0#u32,0#u32,16#u64,0#u64⟩

theorem example_kept : ∃ r, bald_layout_bin_names.default_orphan_name (toStr "") 62#u16 hot ⟨true,true,false,true,false,false,true⟩ = ok r ∧
    r.val = [46#u8,116#u8,101#u8,120#u8,116#u8,46#u8,104#u8,111#u8,116#u8] := by
  obtain ⟨r,run,is⟩ := default_exact (toStr "") 62#u16 hot ⟨true,true,false,true,false,false,true⟩ rfl (text,1#u32) (by simp [bases]) tail (by decide)
  exact ⟨r,run,is.trans (by decide)⟩

theorem example_hint : ∃ w, bald_section_hints.hint header hot 62#u16 (toStr "") false = ok w ∧ (w = 0#u32 ∨ w = word 1#u32 6#u64) := by
  obtain ⟨w,run,is⟩ := hint_exact header hot 62#u16 (toStr "") false (text,1#u32) (by simp [bases]) tail (by decide)
  exact ⟨w,run,is.imp id fun h => h.2⟩

#print axioms example_kept
#print axioms example_hint
end TextPrefixExample
