import PeNeeds

/-! A section of 4,096 zero bytes that begins at a multiple of 32. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result bald_pe_section_placement
open PeNeeds
namespace NeedExample

theorem read : (some 32).getD 16 = alignOf 0xc0600080 := same_align (flags := 0xc0600080) (a := some 32) (by rfl)

#print axioms read
end NeedExample
