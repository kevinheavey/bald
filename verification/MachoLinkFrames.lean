import CoreLinkPatch
import MachoLinkReadAtoms
import MachoLinkRuntimeFrames

/-! The functions that an object's `__eh_frame` describes. x86-64 objects
have a frame for almost every function, and usually a compact record too, which makes
the frame redundant. -/
namespace MachoLink
open CoreLink

/-- Fill in the differences that have relocations. x86-64 assemblers leave them
out, since nothing in an object moves. -/
private def differences (f : ObjectFile) (s : Section) : Result ByteArray :=
  s.fixups.foldlM (init := s.data) fun b q => do
    let some minus := q.kind.minus | return b
    -- With a section, the stored number counts from there already.
    let place : MachoLink.Target → Result Int := fun
      | .section_ _ => return 0
      | .symbol i => match f.symbols[i]? with
        | some y => do
          require (y.location matches .inside _) s!"an unwind record refers to {y.name} in another file"
          return y.value
        | none => throw "an unwind record names a missing symbol"
    let stored := (BitVec.ofNat (8*q.kind.width) (← field s.data q.offset q.kind.width)).toInt
    let value := (← place q.target)-(← place minus)+stored+q.addend
    Patch.put b q.offset (le q.kind.width (value%2^(8*q.kind.width)).toNat)

/-- Where the functions with frames start, in the object's address space. -/
def ObjectFile.frames (f : ObjectFile) : Result (List Nat) := do
  let all ← (f.sections.toList.filter fun s => Read.isFrames s && s.size != 0).mapM fun s =>
    label s!"{s.segment},{s.name}" do
      return (← Runtime.Frames.read (← differences f s) ⟨0,s.address,s.size⟩).filterMap fun r => r.frame.map (·.start)
  return all.flatten

end MachoLink
