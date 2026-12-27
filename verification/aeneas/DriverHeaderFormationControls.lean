import DriverHeaderFormationPc
import DriverHeaderShapeControls

open Aeneas Aeneas.Std Result
namespace DriverHeaderFormation.Controls
open DriverProductionExtent DriverHeaderShape

/-- Reuse the three-host planner input from HeaderShapeControls,
including nonzero local and global symbols and both name-byte lists. -/
theorem possible (strip : Bool) :
    ∃ (r : Request) (z : Sized), r.strip = strip ∧ safe r ∧ form r = ok (z,z.plan.shoff,z.size) ∧
      run r = ok z ∧ Directory r z ∧ z.size.val = (if strip then 8552 else 8776) := by
  let seed : BaldStage.Addresses := ⟨[],[],0,none,none,0,0,fun _ _ => 0,0⟩
  obtain ⟨z,call,d,_,_⟩ := DriverHeaderShape.Controls.possible seed strip
  have check {r : Request} (run_ : run r = ok z) (dir : Directory r z)
      (plain : r.tail.emit_relocs.val = []) (h : r.Limits)
      (total : RunPacking.up 8 (r.last + nameLength r) + 64 * rowCount r =
        if strip then 8552 else 8776) :
      safe r ∧ form r = ok (z,z.plan.shoff,z.size) ∧
      z.size.val = (if strip then 8552 else 8776) := by
    exact ⟨safety h,agrees h plain run_,by rw [dir.endFile,dir.offset,total]⟩
  obtain ⟨bound,actual,total⟩ := check call d rfl
    (limits rfl rfl (Nat.le_refl _) (Nat.le_refl _) (by cases strip <;> decide)
      (fun _ => by cases strip <;> decide)) (by cases strip <;> decide)
  exact ⟨_,z,rfl,bound,actual,call,d,total⟩

theorem wrongSize {r : Request} {z : Sized} (h : r.Limits)
    (plain : r.tail.emit_relocs.val = []) (call : run r = ok z)
    {n : Std.U64} (changed : n.val ≠ z.size.val) :
    form r ≠ ok (z,z.plan.shoff,n) := by
  intro eq
  obtain rfl : n = z.size := congrArg Prod.snd (congrArg Prod.snd
    (Result.ok_injective (eq.symm.trans (agrees h plain call))))
  exact changed rfl

#print axioms possible
#print axioms wrongSize
end DriverHeaderFormation.Controls
