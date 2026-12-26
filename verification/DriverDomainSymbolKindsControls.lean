import DriverDomainByteControls
import EvaluateMatch
import DriverDomainSymbolKindsSelection

namespace LinkReference.Equivalence.DriverDomainSymbolKinds.Controls
open DriverGnuDomain Relr.Elf

/-- Four sections, two symbols. Only the info bytes vary. The symbol
table begins at 320, followed by strings at 368 and one byte of text. -/
private def sample (first second : UInt8) : ByteArray :=
  let zeros := fun n => List.replicate n (0 : UInt8)
  ⟨Array.mk ([127,69,76,70,2,1,1] ++ zeros 9 ++ [1,0,62,0,1] ++ zeros 19 ++
    [64] ++ zeros 11 ++ [64] ++ zeros 5 ++ [64,0,4,0,3,0] ++ zeros 64 ++
    [1,0,0,0,1,0,0,0,6] ++ zeros 15 ++ [137,1] ++ zeros 6 ++ [1] ++ zeros 15 ++ [1] ++ zeros 15 ++
    [7,0,0,0,2] ++ zeros 19 ++ [64,1] ++ zeros 6 ++ [48] ++ zeros 7 ++
    [3,0,0,0,1,0,0,0,8] ++ zeros 7 ++ [24] ++ zeros 7 ++
    [15,0,0,0,3] ++ zeros 19 ++ [112,1] ++ zeros 6 ++ [25] ++ zeros 15 ++ [1] ++ zeros 15 ++
    zeros 4 ++ [first] ++ zeros 19 ++ [23,0,0,0,second,0,1] ++ zeros 17 ++
    [0,46,116,101,120,116,0,46,115,121,109,116,97,98,0,46,115,116,114,116,97,98,0,102,0,195])⟩

private def observed (b : ByteArray) :=
  (Format.readInfo {} 1 62 b).toOption.map fun f =>
    f.symbols.toList.map fun z => (z.binding,z.kind)

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
open DriverDomainByteControls
attribute [local cbv_opaque] image
attribute [local cbv_eval] imageSize imageByte imageNumber SparseFile.get_byte

computed weakBytes : Nat := packBytes (sample 0 0x24)

-- Only the symbol info bytes differ from the base fixture.
noncomputable abbrev ifuncBytes := weakBytes + ((0x2a - 0x24) <<< (8*348))
noncomputable abbrev bindingBytes := weakBytes + ((0x34 - 0x24) <<< (8*348))
noncomputable abbrev kindBytes := weakBytes + ((0x25 - 0x24) <<< (8*348))
noncomputable abbrev nullBytes := weakBytes + (10 <<< (8*324))

private theorem ifuncPacked : Packed (sample 0 0x2a) 394 ifuncBytes := by unfold Packed; kernel_rfl
private theorem bindingPacked : Packed (sample 0 0x34) 394 bindingBytes := by unfold Packed; kernel_rfl
private theorem kindPacked : Packed (sample 0 0x25) 394 kindBytes := by unfold Packed; kernel_rfl
private theorem nullPacked : Packed (sample 10 0x24) 394 nullBytes := by unfold Packed; kernel_rfl

theorem ifuncBytes_is : packBytes (sample 0 0x2a) = ifuncBytes := ifuncPacked.pack
theorem bindingBytes_is : packBytes (sample 0 0x34) = bindingBytes := bindingPacked.pack
theorem kindBytes_is : packBytes (sample 0 0x25) = kindBytes := kindPacked.pack
theorem nullBytes_is : packBytes (sample 10 0x24) = nullBytes := nullPacked.pack

theorem boundary : regular (sample 0 0x24) = true ∧
    observed (sample 0 0x24) = some [(0,0),(2,4)] := by
  rw [checkedImage (b := sample 0 0x24) 394 weakBytes (by kernel_rfl)]
  decide_cbv

/-- The reader still sees the IFUNC. Its name and section are unchanged. -/
theorem ifunc : regular (sample 0 0x2a) = false ∧
    observed (sample 0 0x2a) = some [(0,0),(2,10)] := by
  rw [ifuncPacked.eq]
  decide_cbv

theorem independent : regular (sample 0 0x34) = false ∧ regular (sample 0 0x25) = false ∧
    regular (sample 10 0x24) = false := by
  rw [bindingPacked.eq,kindPacked.eq,nullPacked.eq]
  decide_cbv

#print axioms boundary
#print axioms ifunc
#print axioms independent
end LinkReference.Equivalence.DriverDomainSymbolKinds.Controls
