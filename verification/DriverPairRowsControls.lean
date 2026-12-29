import DriverPairRows

/-! Exercise order and slot identity separately. The two BSS rows have
equal addresses, so interchanging them is invisible in the numeric list. -/
namespace LinkReference.Equivalence.DriverPairRows.Controls
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DriverImageListed
open SystemLink.Meaning SystemLink.Stages.DriverBaseIndex DriverPositiveExample

private def items : Deliveries Nat :=
  [(0,1,8),(0,3,1),(0,4,0),(1,1,1),(1,2,1),(1,3,0)]

private def slots : Read
  | 0,1 => some (0,0)
  | 0,3 => some (1,0)
  | 0,4 => some (2,0)
  | 1,1 => some (0,8)
  | 1,2 => some (1,1)
  | 1,3 => some (2,0)
  | _,_ => none

private def hosts := [4096,8192,8194]

theorem valid :
    Returned items slots ∧
    assigned items slots hosts id = some (sixRows 4096 8192 8194) ∧
    (projection slots some hosts id).address (fun _ _ => true) (1,1) = some 4104 := by
  exact ⟨rfl,rfl,rfl⟩

theorem installed :
    let p := PC.program.grown []
    let w := install p (rows p slots some hosts id) {}
    w.base[((0,4) : Section)]? = some 8194 ∧ w.base[((1,3) : Section)]? = some 8194 ∧
    w.base[((0,2) : Section)]? = none := by
  dsimp only
  have eq := (valid.1.shared (extra := []) rfl (hosts := hosts) rfl id
    (keep := fun _ _ => true) rfl {}).1
  rw [eq,eq,eq]
  rw [DriverImageRequired.unchanged (extra := []) rfl]
  have atoms : (PC.program.atoms.toList.map fun a => (a.file,a.data.index)) =
      [(0,1),(0,3),(0,4),(1,1),(1,2),(1,3)] := by kernel_rfl
  simp [DriverImageRequired.Rows.install,atoms,DriverImageRequired.index,
    DriverImageRequired.Rows.address,projection,slots,hosts,guard,Std.HashMap.getElem_insert]

private def swapped := (items.set 2 (1,3,0)).set 5 (0,4,0)

theorem swappedBss :
    assigned swapped slots hosts id = assigned items slots hosts id ∧
    ¬ Returned swapped slots := by
  exact ⟨rfl,by unfold Returned; decide⟩

private def lost : Read := fun f j => if (f,j) = (1,3) then none else slots f j

theorem lostBss :
    ¬ Returned items lost ∧ assigned items lost hosts id = none ∧
    (projection lost some hosts id).address (fun _ _ => true) (0,4) = some 8194 ∧
    (projection lost some hosts id).address (fun _ _ => true) (1,3) = none := by
  exact ⟨by unfold Returned; decide,rfl,rfl,rfl⟩

private def stale : Read := fun f j => if (f,j) = (1,1) then some (1,0) else slots f j

theorem wrongHost :
    ¬ Returned items stale ∧ assigned items stale hosts id ≠ assigned items slots hosts id ∧
    (projection stale some hosts id).address (fun _ _ => true) (1,1) = some 8192 := by
  exact ⟨by unfold Returned; decide,by decide,rfl⟩

theorem shortStorage :
    assigned items slots [4096,8192] id = none ∧
    (projection slots some [4096,8192] id).address (fun _ _ => true) (0,4) = none := by
  exact ⟨rfl,rfl⟩

#print axioms valid
#print axioms installed
#print axioms swappedBss
#print axioms lostBss
#print axioms wrongHost
#print axioms shortStorage
end LinkReference.Equivalence.DriverPairRows.Controls
