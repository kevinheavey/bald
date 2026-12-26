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

theorem boundary : regular (sample 0 0x24) = true ∧
    observed (sample 0 0x24) = some [(0,0),(2,4)] := by decide +kernel

/-- The reader still sees the IFUNC. Its name and section are unchanged. -/
theorem ifunc : regular (sample 0 0x2a) = false ∧
    observed (sample 0 0x2a) = some [(0,0),(2,10)] := by decide +kernel

theorem independent : regular (sample 0 0x34) = false ∧ regular (sample 0 0x25) = false ∧
    regular (sample 10 0x24) = false := by decide +kernel

#print axioms boundary
#print axioms ifunc
#print axioms independent
end LinkReference.Equivalence.DriverDomainSymbolKinds.Controls
