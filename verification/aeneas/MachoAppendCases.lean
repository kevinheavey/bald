import MachoSectionMerge

/-! An atom of 5 bytes behind 3 others, whose address leaves 2 when divided by 8. -/
open Aeneas Aeneas.Std Result
open bald_macho_section_merge
namespace MachoAppendCases

def section_ : bald_macho_core.OutSec :=
  ⟨"__TEXT","__text",0#u32,1#u32,⟨3#u64,0#u64⟩,0#u64,0#u32,false,0#u32,0#u32,alloc.vec.Vec.new _⟩

/-- Its offset, the section's new size, and the alignment. -/
def placed : Option (Nat × Nat × Nat) :=
  match (append section_ ⟨0#u32,1#u32⟩ ⟨2#u64,3#u32,0#u32⟩ 5#u64).match with
  | .ok (some o,s) => some (o.val,s.extent.size.val,s.align_pow2.val)
  | _ => none

def SeatModulus := placed
def SeatRoom := placed
def SeatAlign := placed

end MachoAppendCases
