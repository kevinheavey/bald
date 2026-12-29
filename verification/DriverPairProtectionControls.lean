import DriverPairProtection

namespace LinkReference.Equivalence.DriverPairProtection.Controls

private def dirs := [["",".text",".note.gnu.property"],["",".data"]]

example : Origin dirs id (0,2) := ⟨dirs.head!,rfl,rfl⟩
example : ¬ Origin dirs id (1,2) := by simp [Origin,dirs]
example : ¬ Origin dirs id (0,1) := by simp [Origin,dirs]
example : candidates [".note.gnu.property.extra",".note.gnu.property"] =
    [".note.gnu.property"] := by decide

private def load (flags : Nat) : SystemLink.Segment := ⟨1,flags,0,4096,288,288,4096,4096⟩
private def last (k : Nat) : SystemLink.Segment := ⟨k,6,0,0,0,0,16,0⟩
private def native := [load 4,load 5,load 6]
private def rows (k : Nat) := native ++ [last k]

private theorem reserved : Reservation {} [] native (rows 0x6474e551) 0 false := by
  refine ⟨rfl,by simp,by simp,?_,rfl,rfl,⟨load 4,List.mem_cons_self,rfl,by decide⟩,
    ⟨last 0x6474e551,by simp [rows],rfl,rfl⟩⟩
  simp [rows,native,DriverReadPages.Fits,load,last]

example : DriverImageHeaders.Placement native (rows 0x6474e551) :=
  (placement reserved rfl rfl rfl).2.2.2

-- A spare row can satisfy the arithmetic by claiming one note group.
-- No such group has a source on this command.
example : ¬ Reservation {} [] native (rows 0x6474e551 ++ [last 4]) 1 false := by
  intro h
  have src := h.groupSource (by decide)
  simp at src

example : ¬ Reservation {} [] native (rows 0x6474e551 ++ [last 0x6474e553]) 0 true := by
  intro h
  exact h.propertySource rfl rfl

example : ¬ DriverImageHeaders.Placement native (rows 0x6474e552) := by
  intro placed
  have bad := kinds placed (s := last 0x6474e552) (by simp [rows])
  simp [last] at bad

example : ¬ DriverImageHeaders.Placement native (rows 0x6474e553) := by
  intro placed
  have bad := kinds placed (s := last 0x6474e553) (by simp [rows])
  simp [last] at bad

end LinkReference.Equivalence.DriverPairProtection.Controls
