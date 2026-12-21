import LinkReferenceDynamic
import LinkReferenceInput

/-! Rust std uses toolchain-specific mangled names. Derive the ABI from
the actual shared library provided with the object. Only function imports
participate, and the system loader remains responsible for the runtime's
own dependencies, TLS and relocations. -/
namespace LinkReference.Dynamic.RustStd
open Relr.Elf Relr.Elf.Objects LinkObjects

def personality := ascii "rust_eh_personality"

structure Library where
  soname : Name
  functions : List Import

def read (b : ByteArray) : ResultOf Library := do
  let d ← Relr.Dynamic.readDir b
  need ((ascii "libstd-").isPrefixOf d.soname && (ascii ".so").isSuffixOf d.soname &&
    !d.soname.contains 47) "expected a Rust libstd SONAME"
  let (count,tables) ← Relr.Dynamic.HashIndex.decode b d.ss d.ts
  let raw ← Relr.Dynamic.readSymbols b d count
  let versions ← Relr.Dynamic.versions b d.ss d.ts d.strs count
  let symbols := Relr.Dynamic.symbolsOf ⟨b,0,none⟩ d versions raw
  let names := raw.map Relr.Dynamic.DynSym.name
  let exports := Relr.Dynamic.publicIndices symbols
  need (tables.all fun t => t.valid names exports) "invalid Rust hash table"
  let functions := (symbols.zip raw).filterMap fun (s,r) =>
    if Relr.Dynamic.publicRow s && !s.hiddenVersion && s.versionName.isNone &&
       r.info == 0x12 && r.shndx < 0xff00 &&
       (r.name == personality || (ascii "_R").isPrefixOf r.name || (ascii "_ZN").isPrefixOf r.name) &&
       d.ss.any (Relr.Mapping.resident r.value) then
      some (Import.mk r.name 2 d.soname none)
    else none
  need (functions.any (·.name == personality)) "missing Rust personality"
  return ⟨d.soname,functions⟩

inductive Operand where
  | call
  | load (rex modrm : Nat)

def Operand.opcode : Operand → List Nat
  | .call => [0xff,0x15]
  | .load rex modrm => [rex,0x8b,modrm]

structure Use where
  owner : Nat
  offset : Nat
  name : Name
  operand : Operand

/-- LLVM either calls indirectly with FF 15 disp32 or loads a
function pointer for reuse with MOV r64,[rip+disp32]. Keep the
register bits in the opcode for the physical audit. -/
def text (b : ByteArray) (f : FileInfo) (md : Metadata) (s : Section) (name : Name) :
    ResultOf (Part × List Use) := do
  need (s.flags == 6 && s.kind == 1 && (tablesFor f s).all fun t =>
    t.kind == 4 && t.stride == 24 && t.size%24 == 0 && t.link == f.table) "invalid Rust text"
  let mut direct := []
  let mut uses := []
  for p in rowOffsets f s do
    if number b (p+8) 4 == 9 then
      let offset := number b p 8
      let some sym := f.symbols[number b (p+12) 4]? | throw "unknown GOT symbol"
      need (sym.sect == 0 && sym.binding == 1 &&
        offset ≥ 2 && offset+4 ≤ s.size && number b (p+16) 8 == 2^64-4 &&
        number b (s.start+offset) 4 == 0) "invalid Rust GOTPCREL field"
      let endPos := s.start+offset
      let operand ← if number b (endPos-2) 2 == 0x15ff then pure Operand.call else do
        let rex := bytes b (endPos-3)
        let modrm := bytes b (endPos-1)
        need (offset ≥ 3 && [0x48,0x4c].contains rex && bytes b (endPos-2) == 0x8b &&
          modrm &&& 0xc7 == 5) "invalid Rust GOTPCREL instruction"
        pure (.load rex modrm)
      uses := Use.mk s.index offset sym.name operand :: uses
    else
      let .inl r ← runtimeRow 0 b f s s.index p | throw "unsupported Rust relocation"
      direct := r :: direct
  let labels := f.symbols.toList.filter fun sym => sym.sect == s.index && !sym.name.isEmpty
  let block : LinkPlan.Block := ⟨md.object,s.index,direct.reverse,false,false,[]⟩
  let align := number b (number b 40 8 + s.index*64 + 48) 8
  return (⟨block,s.size,s.flags,false,name,align,labels,s.stride⟩,uses.reverse)

end LinkReference.Dynamic.RustStd
