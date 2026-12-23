import LinkReferenceDynamicRelrProofs
import LinkReferenceDynamicGotProofs

/-! GOT indirection may survive local binding. Each distinct target
gets a RELATIVE word following all symbolic GLOB_DAT words. -/
namespace LinkReference.Dynamic
open Relr.Elf Relr.Dynamic Relr.Dynamic.PltX86

namespace Fixups
variable {x : Fixups} {a d : FixedAccess}

theorem anchorAt (h : a ∈ x.fixed) :
    x.anchors[x.anchors.idxOf a.anchor]? = some a.anchor := by
  have mem : a.anchor ∈ x.anchors := List.mem_eraseDups.mpr (List.mem_map_of_mem h)
  have lt := List.idxOf_lt_length_iff.mpr mem
  exact List.getElem?_eq_some_iff.mpr ⟨lt,List.getElem_idxOf lt⟩

theorem fixedSharing (m : Map) (ha : a ∈ x.fixed) (hd : d ∈ x.fixed) :
    x.fixedTarget m a = x.fixedTarget m d ↔ a.anchor = d.anchor := by
  unfold fixedTarget
  constructor
  · intro same
    have eq : x.anchors.idxOf a.anchor = x.anchors.idxOf d.anchor := by omega
    have hit := anchorAt ha
    rw [eq,anchorAt hd] at hit
    exact (Option.some.inj hit).symm
  · intro same
    rw [same]

theorem separateSlots (m : Map) (a : FixedAccess) {r : Access} (h : r ∈ x.indirect) :
    x.target m r+8 ≤ x.fixedTarget m a := by
  have lt := (List.getElem?_eq_some_iff.mp (slot h)).1
  unfold target fixedTarget
  omega

end Fixups

end LinkReference.Dynamic
