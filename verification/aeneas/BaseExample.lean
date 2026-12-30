import BaseBlocks

/-! Three fields on two pages, for which the assumptions of `loader_finds_sites` hold. -/
open Aeneas Aeneas.Std Result bald_pe_write_reloc
open PeBytes (raw)
open BaseBlocks
namespace BaseExample

def sites : Slice Site := .from [(0x1008#u64,10#u16),(0x1010#u64,10#u16),(0x2004#u64,3#u16)] (by simp; scalar_tac)

/-- **A loader finds the three fields** in a table at address 16. -/
theorem found : ∃ out, base_blocks sites = ok (.Ok out) ∧ ∃ m : PeLink.Tables.Memory, m.relocations 16 out.val.length = .ok [(0x1008,10),(0x1010,10),(0x2004,3)] := by
  have room : 16*sites.val.length ≤ Std.Usize.max := by simp [sites]; scalar_tac
  obtain ⟨r,run,is⟩ := Straight.result (base_blocks_refines sites room)
  cases r with
  | Err e =>
    have bad : Bad sites.val := is
    simp [Bad,sites] at bad
  | Ok out =>
    refine ⟨out,run,_,loader_finds_sites sites out _ 16 room run ?_ ?_ (PeLink.Tables.Memory.holds_flat (List.replicate 16 0) [] (raw out.val))⟩
    · intro s h
      simp [sites] at h
      rcases h with rfl | rfl | rfl <;> decide
    · have same : raw out.val = (PeLink.Tables.pages (sites.val.map field)).flatMap PeLink.Tables.blockBytes := is.1
      rw [← PeBytes.raw_length,same]
      with_unfolding_all decide

#print axioms found
end BaseExample
