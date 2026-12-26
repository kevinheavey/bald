import DriverDomainByteControls
import EvaluateMatch
import DriverDomainNamesSelection

namespace LinkReference.Equivalence.DriverDomainNames.Tests
open DriverGnuDomain SystemLink

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

/-- A four-row ELF64 object. Both tables use the same string table.
Switch only the name offsets in the null row and the code row. -/
private def object (code : Nat) (nullName := 0) : ByteArray :=
  let names := "\x00.symtab\x00.strtab\x00.text\x00.eh_frame\x00.sframe\x00.textX\x00".toUTF8
  let words : List Nat := [
    0x10102464c457f,0,0x1003e0001,0,0,64,0x4000000000,0x3000400400000,
    nullName,0,0,0,0,0,0,0,
    2^32+code,6,0,344,1,0,1,0,
    2*2^32+1,0,0,320,24,3,8,24,
    3*2^32+9,0,0,345,names.size,0,1,0,
    0,0,0]
  let b : ByteArray := ⟨(words.flatMap fun w =>
    (List.range 8).map fun i => UInt8.ofNat (w / 256^i)).toArray⟩
  b.push 195 ++ names

private def decoded (b : ByteArray) (i : Nat) : Option (String × Bool × Bool) := do
  let o ← (ObjectFile.read "a.o" b).toOption
  let c ← o.sections[i]?
  return (c.name, Frames.named c, Traces.named c)

open DriverDomainByteControls
attribute [local cbv_opaque] image
attribute [local cbv_eval] imageSize imageByte imageNumber imageExtract SparseFile.get_byte

computed textBytes : Nat := packBytes (object 17)

-- Only the section name offsets differ from the base fixture.
noncomputable abbrev unwindBytes := textBytes + ((23 - 17) <<< (8*128))
noncomputable abbrev traceBytes := textBytes + ((33 - 17) <<< (8*128))
noncomputable abbrev nullBytes := textBytes + (23 <<< (8*64))
noncomputable abbrev longerBytes := textBytes + ((41 - 17) <<< (8*128))

private theorem unwindPacked : Packed (object 23) 393 unwindBytes := by unfold Packed; kernel_rfl
private theorem tracePacked : Packed (object 33) 393 traceBytes := by unfold Packed; kernel_rfl
private theorem nullPacked : Packed (object 17 23) 393 nullBytes := by unfold Packed; kernel_rfl
private theorem longerPacked : Packed (object 41) 393 longerBytes := by unfold Packed; kernel_rfl

theorem unwindBytes_is : packBytes (object 23) = unwindBytes := unwindPacked.pack
theorem traceBytes_is : packBytes (object 33) = traceBytes := tracePacked.pack
theorem nullBytes_is : packBytes (object 17 23) = nullBytes := nullPacked.pack
theorem longerBytes_is : packBytes (object 41) = longerBytes := longerPacked.pack

theorem positive : regular (object 17) = true ∧
    decoded (object 17) 1 = some (".text",false,false) := by
  rw [checkedImage (b := object 17) 393 textBytes (by kernel_rfl)]
  decide_cbv

theorem unwind : regular (object 23) = false ∧
    decoded (object 23) 1 = some (".eh_frame",true,false) := by
  rw [unwindPacked.eq]
  decide_cbv

theorem trace : regular (object 33) = false ∧
    decoded (object 33) 1 = some (".sframe",false,true) := by
  rw [tracePacked.eq]
  decide_cbv

/-- The null row really can fool a name-only test. -/
theorem nullRow : regular (object 17 23) = true ∧
    decoded (object 17 23) 0 = some (".eh_frame",true,false) := by
  rw [nullPacked.eq]
  decide_cbv

theorem longer : regular (object 41) = false := by
  rw [longerPacked.eq]
  decide_cbv

#print axioms longer
#print axioms positive
#print axioms unwind
#print axioms trace
#print axioms nullRow
end LinkReference.Equivalence.DriverDomainNames.Tests
