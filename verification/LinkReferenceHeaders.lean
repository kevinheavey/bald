import LinkReferenceElf

/-! Shared ELF64 program header readers for static and dynamic images. -/
namespace LinkReference
open Relr.Elf Relr.Mapping

def readProgram (b : ByteArray) (i : Nat) : Program :=
  let p := number b 32 8 + i * number b 54 2
  ⟨header b 8 p,number b (p+4) 4,number b (p+48) 8,number b (p+24) 8⟩

def loads (b : ByteArray) := (List.range (number b 56 2)).map (readProgram b)

def segments (b : ByteArray) := (loads b).map Program.segment

/-- Check the program table extent before traversing it. -/
def Stripped.bounded (b : ByteArray) : Bool :=
  decide (64 ≤ b.size ∧ number b 54 2 = 56 ∧ 64 ≤ number b 32 8 ∧
    number b 32 8 + 56 * number b 56 2 ≤ b.size ∧
    0 < number b 56 2 ∧ 56 * number b 56 2 ≤ 65536)

end LinkReference
