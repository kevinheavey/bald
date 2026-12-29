import DriverFrameMatchScan
import DriverEmptyUnwindControls

namespace LinkReference.Equivalence.DriverFrameMatch.Controls
open DriverFrameStorage DriverEmptyUnwind DriverProductionObserve.WriterShortcut

private def rows : Table := [[⟨0,0⟩,⟨2,7⟩],[⟨~~~4,8⟩]]
private def candidates : List Index := [(0,0),(0,1),(1,0),(1,2)]
private def refs := referenced rows candidates (fun _ => none)

private def tail (wide : Bool) (base : UInt64) : Tail Nat Bool Nat :=
  ⟨⟨0,0,wide⟩,fun _ => some 42,fun _ _ => some base⟩

private def shape (wide : Bool) (base : UInt64) : Returned Nat Bool Nat :=
  ⟨42,⟨0,base,wide⟩,(none,none)⟩

theorem both (checked wide : Bool) :
    returned (plain wide (fun _ => some 42) (fun _ _ => some ())) checked refs
      (fun _ => 9) = some (shape wide 0) := by
  cases checked <;> rfl

/-- A real sentinel reaches the slow path. Errors propagate and a positive
answer allocates a section even though the record size is still zero. -/
theorem sentinel (checked : Bool) :
    let scan := referenced [[⟨1,0⟩]] candidates
    returned (tail false 0) checked (scan (fun _ => none)) (fun _ => 9) = none ∧
    returned (tail false 0) checked (scan (fun _ => some true)) (fun _ => 9) =
      some {shape false 0 with ids := (some 9,none)} := by
  cases checked <;> exact ⟨rfl,rfl⟩

private def fields (v : Returned Nat Bool Nat) : Fields Unit Unit Nat :=
  ⟨none,none,none,v.ids.1⟩

/-- Neither no writes nor equality of both identifiers lets us replace
the full frame description. Exercise both scheduling branches. -/
theorem changed (checked serial : Bool) (bytes : ByteArray)
    (calls : CallsAt Unit ByteArray Nat Unit) :
    returned (tail true 16) checked refs (fun _ => 9) = some (shape true 16) ∧
    (shape true 16).ids = (shape false 0).ids ∧
    scheduled (execute (fields (shape true 16)) serial calls () bytes) (fun _ => none) = some [] ∧
    shape true 16 ≠ shape true 0 ∧ shape true 0 ≠ shape false 0 := by
  refine ⟨by cases checked <;> rfl,rfl,?_,by decide,by decide⟩
  rw [write_sections _ _ _ _ _ rfl rfl rfl rfl]
  rfl

theorem failed (checked : Bool) :
    returned {tail false 0 with finish := fun _ => none} checked refs (fun _ => 9) = none ∧
    returned {tail false 0 with assign := fun _ _ => none} checked refs (fun _ => 9) = none := by
  cases checked <;> exact ⟨rfl,rfl⟩

#print axioms both
#print axioms sentinel
#print axioms changed
#print axioms failed
end LinkReference.Equivalence.DriverFrameMatch.Controls
