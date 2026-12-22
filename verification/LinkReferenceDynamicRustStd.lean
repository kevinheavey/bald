import LinkReferenceDynamic
import LinkReferenceInput

/-! Rust std uses toolchain-specific mangled names. Derive the ABI from
the actual shared library provided with the object. The system loader
remains responsible for the runtime's own dependencies, TLS and relocations. -/
namespace LinkReference.Dynamic.RustStd
open Relr.Elf Relr.Elf.Objects LinkObjects

def personality := ascii "rust_eh_personality"

structure Library where
  soname : Name
  exports : List Import

/-- The standard library can also export state shared by generated code.
Require a sized Rust object and a real PT_LOAD covering the object. -/
def exportRow (b : ByteArray) (d : Relr.Dynamic.DynDir) (off : Nat) :
    Nat × Relr.Dynamic.Symbol × Relr.Dynamic.DynSym → Option Import
  | (i,s,r) =>
    let size := number b (off+i*24+16) 8
    let mangled := (ascii "_R").isPrefixOf r.name || (ascii "_ZN").isPrefixOf r.name
    if Relr.Dynamic.publicRow s && !s.hiddenVersion && s.versionName.isNone &&
       ((r.info == 0x12 && (r.name == personality || mangled)) ||
        (r.info == 0x11 && size > 0 && mangled)) && r.shndx < 0xff00 &&
       d.ss.any (fun segment => Relr.Mapping.resident r.value segment &&
         r.value+size ≤ segment.vaddr+segment.memsz) then
      some (Import.mk r.name (r.info%16) d.soname none)
    else none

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
  let some addr := d.ts.lookup 6 | throw "missing Rust symbol table"
  let some off := Relr.Mapping.mapRange d.ss b.size addr (count*24)
    | throw "unmapped Rust symbol table"
  let abi := (symbols.zip raw).indexed.filterMap (exportRow b d off)
  need (abi.any (·.name == personality)) "missing Rust personality"
  return ⟨d.soname,abi⟩

end LinkReference.Dynamic.RustStd
