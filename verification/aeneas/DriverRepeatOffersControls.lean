import DriverRepeatOffers

namespace LinkReference.Equivalence.DriverRepeatOffers.Controls
open DriverProductionRoot DriverProductionObserve
open DriverRepeatRefusal (regular)
set_option maxRecDepth 16384

/-- Skip the null row, a local and an undefined reference. Expand the
default version in place and keep the later weak offer of the same name. -/
private def mixed : Fields :=
  ⟨5,fun j => if j = 2 then [102,64,64,86] else [102],
    fun j => if j = 1 then 0 else if j = 4 then 32 else 16,
    fun j => if j = 3 then 0 else 1⟩

theorem aliases :
    offers mixed = [⟨"f",2,.regular false⟩,⟨"f@V",2,.regular false⟩,⟨"f",4,.regular true⟩] ∧
    regular "f" 7 (offers mixed) = [⟨7,2,false⟩,⟨7,4,true⟩] := by
  cbv

theorem changed :
    regular "f" 7 (offers {mixed with spelling := fun _ => [103]}) = [] ∧
    regular "f" 7 (offers {mixed with sectionIndex := fun _ => 0}) = [] ∧
    regular "f" 7 (offers {mixed with info := fun _ => 0}) = [] := by
  cbv

/-- The production buffer contract rules out a deduplicated or swapped
walk even when the two loaded objects themselves are equal. -/
theorem occurrences {T : LinkRoutes.Types} {front : Front T} {fs : CoreLink.Files}
    {x : T.Settings} {bytes : T.Object → ByteArray} {raw : Inputs T.Object}
    (disk : DriverScopeDisk.Reads fs .repeated) (reads : Reads front fs x bytes)
    (batch : expand front fs x paths = some raw)
    {us : List T.Object} (loaded : us = raw.map Raw.object) :
    let seen := us.zipIdx.flatMap fun (u,i) => regular "f" i (offers (decode (bytes u)))
    seen ≠ [⟨0,1,false⟩] ∧ seen ≠ [⟨1,1,false⟩,⟨0,1,false⟩] := by
  have eq := visits disk batch (bufferReaders disk reads) loaded
  dsimp only [Function.comp_apply] at eq
  dsimp only
  rw [eq]
  constructor <;> intro h <;> cases h

#print axioms aliases
#print axioms changed
#print axioms occurrences
end LinkReference.Equivalence.DriverRepeatOffers.Controls
