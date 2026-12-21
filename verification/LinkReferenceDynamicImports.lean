import DynLazyGroup
import LinkReferenceDynamicLayout

/-! Resolve ordinary undefined names against direct libraries in command
order. Copy version names across files, never their private indices. -/
namespace LinkReference.Dynamic
open Relr.Elf Relr.Dynamic

structure Import where
  name : Name
  kind : Nat
  provider : Name
  version : Option Name
  deriving DecidableEq

def Import.requirement (i : Import) := i.version.map (i.provider,·)

def readLibrary (src : Source) : Except String Dso := do
  need (src.machine == 62 && src.elfType == 3) "expected x86-64 shared library"
  let ⟨o,_⟩ ← readLazyObject src
  return o

def offers (o : Dso) : List Import :=
  (o.symbols.zip o.raw).filterMap fun (s,r) =>
    if publicRow s && !s.hiddenVersion && r.shndx < 0xff00 then
      some ⟨s.name,r.info%16,o.dir.soname,s.versionName⟩
    else none

def resolveImport (scope : List Import) (s : Objects.Symbol) : Except String Import := do
  need (s.binding == 1 && s.value == 0 && s.size == 0) "expected a strong undefined symbol"
  let some imp := scope.find? (·.name == s.name) | throw "unresolved import"
  need (s.kind == 0 || s.kind == imp.kind) "import type mismatch"
  return imp

structure Reference where
  offset : Nat
  sym : Nat
  call : Bool
  addend : Nat
  deriving DecidableEq

def references (b : ByteArray) (f : Objects.FileInfo) (undefs : List Objects.Symbol)
    (r : Objects.Section) : Except String (List Reference) := do
  let some target := f.sections[r.info]? | throw "bad relocation target"
  need (r.kind == 4 && r.stride == 24 && r.size%24 == 0 && r.link == f.table &&
    (target.flags == 3 || target.flags == 6) && target.kind == 1) "expected data or text RELA"
  let call := target.flags == 6
  (List.range (r.size/24)).mapM fun i => do
    let p := r.start + i*24
    let off := number b p 8
    let info := number b (p+8) 8
    let some s := f.symbols[info / 2^32]? | throw "bad relocation symbol"
    let addend := number b (p+16) 8
    need (s.sect == 0 && s.binding == 1) "expected external relocation"
    if call then
      need (off > 0 && off+4 ≤ target.size && info%2^32 == 4 && addend == 2^64-4 &&
        [0xe8,0xe9].contains (bytes b (target.start+off-1))) "expected PLT32 call or jump"
    else
      need (off+8 ≤ target.size && info%2^32 == 1) "expected in-range R_X86_64_64 import"
    let idx := (undefs.map Objects.Symbol.name).idxOf s.name
    need (idx < undefs.length) "missing import slot"
    return ⟨off,idx+1,call,addend⟩

end LinkReference.Dynamic
