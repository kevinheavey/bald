import DriverRelaJoin
import DriverExtentLayout

/-! Discharge both writer bounds from the placed, file-backed rooms.
The section identities and the allocator's sizes before placement remain
inputs. Neither final place size is assumed. -/
namespace DriverRelaJoin
open SystemLink.Stages DriverRelaCursor

variable {image : LayoutImage} {rooms : Array LayoutRoom}

private theorem placedRoom (checked : DriverExtent.Checked image rooms)
    (kept : image.kept rooms) {r : LayoutRoom} {p : Place}
    (mem : (r,p) ∈ image.all rooms) (filed : r.zero = false) (positive : 0 < r.size) :
    p.offset + r.size ≤ image.finish ∧ p.addr + r.size ≤ 2^47 := by
  have size := List.all_eq_true.mp (Bool.and_eq_true_iff.mp kept).2 (r,p) mem
  simp [filed] at size
  have solid : (r,p) ∈ image.solid rooms := by
    simp [LayoutImage.solid,mem,LayoutRoom.ghost,filed,size,Nat.ne_of_gt positive]
  have stored := List.all_eq_true.mp checked.mapped (r,p) solid
  simp only [filed,Bool.false_or,List.any_eq_true] at stored
  obtain ⟨h,load,hit⟩ := stored
  have bounds := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked.paged).1 h load
  simp only [LayoutImage.stored,Bool.and_eq_true,decide_eq_true_eq] at hit bounds
  have := checked.fits solid filed
  omega

/-- Active JMPREL, where configure_plt_relocations includes all physical
keys and configure_ifunc_sections has allocated one word per key. -/
theorem placed {K : Type} (m : Mode) (keys : List K) (pltSyms : List Nat)
    (descriptors : Nat) (raw : K → Option Address) (b : ByteArray)
    (active : keys ≠ []) (resolved : ∀ k ∈ keys, ∃ r, raw k = some r)
    (checked : DriverExtent.Checked image rooms) (kept : image.kept rooms)
    (loaded : image.finish ≤ b.size) (host : b.size < 2^64)
    {rela igot : LayoutRoom} {table words : Place}
    (reloc : (rela,table) ∈ image.all rooms) (slots : (igot,words) ∈ image.all rooms)
    (data : rela.zero = false) (init : igot.zero = false)
    (allocated : rela.size = (pltSyms.length + keys.length + descriptors) * 24)
    (reserved : igot.size = keys.length * 8) :
    Published m ⟨keys,pltSyms,descriptors,table.offset,words.addr⟩ raw b := by
  have n := List.length_pos_iff.mpr active
  have file := (placedRoom checked kept reloc data (by omega)).1
  have got := (placedRoom checked kept slots init (by omega)).2
  apply joined _ _ _ _ resolved _ host
  · simp only [Inputs.igotEnd,Relr.Dynamic.Wire.layout]
    omega
  · simp only [Inputs.tableEnd,Relr.Dynamic.Wire.layout]
    omega

#print axioms placed
end DriverRelaJoin
