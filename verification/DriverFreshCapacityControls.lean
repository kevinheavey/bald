import DriverFreshCapacity

namespace DriverFreshCapacity.Controls
open LinkRoutes

/-- The byte just beyond the requested file can be nonzero. -/
def live : OS Unit where
  metadata _ := some 0
  extend _ n := some (DriverFreshZeros.resize ByteArray.empty n)
  fileLen _ d := some d.size
  pages _ d _ := some fun i => d.data[i]?.getD 255

theorem stable : Stable live () := by
  constructor
  · intro d k h
    exact (Option.some.inj h).symm
  · intro d k read h i _ hi
    cases Option.some.inj h
    simp [Array.getElem?_eq_getElem (show i < d.data.size from hi)]

theorem extension : EmptyExtension live () := by
  constructor
  · intro k d h
    cases Option.some.inj h
    exact Array.size_ofFn
  · intro k d h i hi
    cases Option.some.inj h
    simp [DriverFreshZeros.resize,hi]

theorem supported {n sym : Nat} (small : 0 < n ∧ n < 65536) (fits : sym ≤ n) :
    acquire live () sym n = some (zeros n) := by
  let d := DriverFreshZeros.resize ByteArray.empty n
  have len : d.size = n := Array.size_ofFn
  have valid : n < 2^63 := by omega
  have mapped : mapMut live () d = some
      (⟨Array.ofFn fun i : Fin n => d.data[i.val]?.getD 255⟩ : ByteArray) := by
    simp [mapMut,live,len,valid,guard]
  obtain ⟨_,cap,_,view⟩ := initial stable extension rfl (show live.extend () n = some d from rfl)
    mapped small fits
  exact view.trans (DriverFreshZeros.mapped_eq (Nat.le_of_eq cap.symm) (by simp))

def stale : OS Unit := {live with fileLen := fun _ _ => some 3}

theorem short : acquire stale () 4 4 = none ∧ ¬ Stable stale () := by
  refine ⟨by decide,fun h => ?_⟩
  have bad : 3 = ByteArray.empty.size := h.measured _ 3 rfl
  contradiction

def dirty : OS Unit := {live with pages := fun _ _ _ => some fun _ => 1}

/-- The length check alone does not protect the initialization. -/
theorem wrongByte :
    acquire dirty () 1 1 = some ⟨#[1]⟩ ∧
    acquire dirty () 1 1 ≠ some (zeros 1) ∧ ¬ Stable dirty () := by
  refine ⟨by decide,by decide,fun h => ?_⟩
  have bad := h.shared (zeros 1) 1 (fun _ => 1) rfl 0 (by decide) (by decide)
  contradiction

theorem refused :
    acquire {live with metadata := fun _ => some 1} () 1 4 = none ∧
    acquire {live with extend := fun _ _ => none} () 1 4 = none ∧
    acquire {live with fileLen := fun _ _ => none} () 1 4 = none ∧
    acquire {live with pages := fun _ _ _ => none} () 1 4 = none ∧
    acquire live () 5 4 = none ∧ acquire live () 0 65536 = none ∧
    mapMut {live with fileLen := fun _ _ => some (2^63)} () ByteArray.empty = none := by
  decide

#print axioms supported
#print axioms short
#print axioms wrongByte
#print axioms refused
end DriverFreshCapacity.Controls
