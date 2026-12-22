import LinkReferenceRiscVMetadata
import LinkReferenceLoad

/-! A named external executable can order attributes differently,
add implied ISA extensions or omit a default-valued tag. The input
requirements must still be represented in the output. -/
namespace LinkReference.RiscV.Attributes
open LinkObjects Relr.Elf Relr.Elf.Objects

def covers (expected actual : ABI) : Bool :=
  expected.stack == actual.stack && expected.atomics == actual.atomics &&
  expected.x3 == actual.x3 && expected.unaligned == actual.unaligned &&
  expected.isa.all fun e => actual.isa.any fun f =>
    f.name == e.name && Extensions.key e ≤ Extensions.key f

def audit (data : List Nat) (b : ByteArray) : ResultOf Unit := do
  let f ← readInfoFor 8 2 243 b
  let rows := f.sections.toList.filter (·.kind == 0x70000003)
  if data.isEmpty && rows.isEmpty then return ()
  let [s] := rows | throw "expected one RISC-V attributes section"
  let some names := f.sections[sectionNames b]? | throw "missing section name table"
  let h := number b 40 8 + s.index*64
  let name ← nameAt b names (number b h 4)
  need (name == LinkReserved.ascii ".riscv.attributes" && number b (h+16) 8 == 0 &&
    number b (h+48) 8 == 1 && s.link == 0 && s.info == 0 && s.stride == 0)
    "invalid RISC-V attributes header"
  let expected ← decode data
  let actual ← sectionABI b s
  need (covers expected actual) "inconsistent RISC-V attributes"
  -- Declared PHDRS can omit the non-load segment. BFD writes p_memsz
  -- zero while LLD and Bald use the section size.
  let views := (loads b).filter (·.segment.kind == 0x70000003)
  need (views.length ≤ 1 && views.all fun p =>
    p.segment.offset == s.start && p.segment.vaddr == 0 && p.segment.filesz == s.size &&
    (p.segment.memsz == 0 || p.segment.memsz == s.size) && p.flags == 4 && p.align == 1)
    "invalid RISC-V attributes program header"

end LinkReference.RiscV.Attributes
