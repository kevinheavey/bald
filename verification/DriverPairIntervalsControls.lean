import DriverPairIntervals

namespace LinkReference.Equivalence.DriverPairIntervals.Controls
open Relr.Mapping

private def pair : Pair := ⟨32,16,33,4,13⟩
private def data : LinkReference.Program := ⟨⟨1,13,16,2,5⟩,6,1,16⟩
private def code : LinkReference.Program := ⟨⟨1,4,32,9,9⟩,5,1,32⟩

/-- Data first in memory, code first on disk. The empty BSS host
points into code without reserving a byte there. -/
example : Carried pair [data,code] ∧ HostsAt pair [(32,9),(16,2),(33,0)] ∧
    layoutOk [data.segment,code.segment] 15 = true := by
  exact ⟨⟨⟨code,by simp,rfl,by decide,by decide,rfl⟩,
    ⟨data,by simp,rfl,by decide,by decide,rfl⟩⟩,⟨rfl,rfl,rfl⟩,by decide⟩

/-- A ninth code byte falling in the zero tail cannot be read from disk. -/
example : ¬ Stored ⟨⟨1,4,32,8,9⟩,5,1,32⟩ 5 32 4 9 := by
  intro h
  exact (by decide : ¬(32+9 ≤ 32+8)) h.stop

/-- All bytes fit but the job is displaced one byte. -/
example : ¬ Stored code 5 32 5 9 := by
  intro h
  exact (by decide : (5 : Nat) ≠ 4) h.file

example : layoutOk [data.segment,code.segment] 14 = false := by decide

/-- Only the zero tail of data collides with the following load. -/
example : layoutOk [data.segment,⟨1,4,20,9,9⟩] 15 = false ∧
    layoutOk [data.segment,⟨1,4,21,9,9⟩] 15 = true := by decide

/-- A BSS-only offset beyond EOF is harmless until a file byte is claimed. -/
example : layoutOk [⟨1,70,32,0,3⟩] 15 = true ∧
    layoutOk [⟨1,70,32,1,3⟩] 15 = false := by decide

example : offsetOf [data.segment] 17 = some 14 ∧ offsetOf [data.segment] 18 = none ∧
    loadedByte [data.segment] (fun _ => 7) 17 = some 7 ∧
    loadedByte [data.segment] (fun _ => 7) 18 = some 0 ∧
    loadedByte [data.segment] (fun _ => 7) 21 = none := by decide

end LinkReference.Equivalence.DriverPairIntervals.Controls
