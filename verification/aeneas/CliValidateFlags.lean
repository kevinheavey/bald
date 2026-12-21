import CliSchema

/-! Project the three vocabulary bits of the packed result to three
independent longest matches. The combined table has ELF, Mach-O and
MinGW in that order. COFF has a separate folded lookup. -/
open Aeneas Aeneas.Std Result CliTrie
namespace CliWidths.Check
set_option maxHeartbeats 1500000

theorem bits (m : Std.U8) :
    (m &&& 1#u8 != 0#u8) = bit m 0 ∧ (m &&& 4#u8 != 0#u8) = bit m 2 ∧
    (m &&& 6#u8 != 0#u8) = (bit m 1 || bit m 2) := by
  have nz (b : Std.U8) : (b != 0#u8) = (List.range 8).any (bit b) := by
    rw [← anyBit]
    apply Bool.eq_iff_iff.mpr
    simp
  have indices : List.range 8 = [0,1,2,3,4,5,6,7] := by decide +kernel
  simp only [nz, indices, List.any_cons, List.any_nil]
  simp [bit]

variable {σ : Type} [Tables σ]

def hit (w : Str) (k : Nat) : Bool := (Tables.combined.choice false w k).isSome

theorem vocabularies (w : Str) :
    ∃ m n, bald_driver_options_trie.lookup Tables.combined.nodes w false = ok (m,n) ∧
      (m &&& 1#u8 != 0#u8) = hit w 0 ∧ (m &&& 4#u8 != 0#u8) = hit w 2 ∧
      (m &&& 6#u8 != 0#u8) = (hit w 1 || hit w 2) := by
  obtain ⟨⟨m,n⟩, read, each⟩ := recognize _ w false Tables.combined.root
  rw [read]
  refine ⟨m,n,rfl,?_⟩
  rw [(bits m).1, (bits m).2.1, (bits m).2.2]
  exact ⟨(each 0).1, (each 2).1, congrArg₂ (· || ·) (each 1).1 (each 2).1⟩

end CliWidths.Check
