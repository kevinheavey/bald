import DriverContentReturn

namespace DriverContentReturn.Controls
open LinkRoutes CoreLink DriverWriters

private def inputs : Pieces := [(1,⟨#[3,4,5]⟩),(2,⟨#[6,7]⟩)]
private def notes (b : ByteArray) := Patch.put b 3 ⟨#[8]⟩

/-- The second copy overlaps the first. Notes must see the second copy. -/
theorem overlap :
    run id inputs notes (zeros 5) = .ok ⟨#[0,3,6,8,0]⟩ := by rfl

theorem reversed :
    run id inputs.reverse notes (zeros 5) ≠ run id inputs notes (zeros 5) := by
  intro eq
  have byte := congrArg (fun r => r.toOption.map fun b => b.data[2]?) eq
  change some (some (4 : UInt8)) = some (some 6) at byte
  contradiction

theorem earlyNotes :
    (notes (zeros 5)).bind (fun b => Patch.puts b inputs) ≠ run id inputs notes (zeros 5) := by
  intro eq
  have byte := congrArg (fun r => r.toOption.map fun b => b.data[3]?) eq
  change some (some (7 : UInt8)) = some (some 8) at byte
  contradiction

theorem short (next : ByteArray → Except Nat ByteArray) :
    run (fun _ => 12) inputs next (zeros 3) = .error 12 := by rfl

theorem refusal :
    run (fun _ => 12) inputs (fun _ => .error 13) (zeros 5) = .error (13 : Nat) := by rfl

#print axioms overlap
#print axioms reversed
#print axioms earlyNotes
#print axioms short
#print axioms refusal
end DriverContentReturn.Controls
