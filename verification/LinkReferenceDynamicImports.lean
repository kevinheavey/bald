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

def versionNameOk (n : Name) :=
  !n.isEmpty && !n.contains 0 && !n.contains 64 && VersionTable.hash n != 0

/-- In an ET_REL name, a single '@' requests a specific version or
defines a non-default alias. '@@' is reserved for default definitions. -/
def spelling (raw : Name) : Except String (Name × Option Version) := do
  let named := fun base version hidden => do
    need (!List.isEmpty base && versionNameOk version) "invalid symbol version"
    pure (base,some (Version.mk version hidden none))
  match raw.splitOn 64 with
  | [base] => return (base,none)
  | [base,v] => named base v true
  | [base,[],v] => named base v false
  | _ => throw "invalid symbol version"

structure Offer extends Import where
  hidden : Bool

def offers (o : Dso) : List Offer :=
  (o.symbols.zip o.raw).filterMap fun (s,r) =>
    if publicRow s && r.shndx < 0xff00 then
      some ⟨⟨s.name,r.info%16,o.dir.soname,s.versionName⟩,s.hiddenVersion⟩
    else none

def resolveImport (scope : List Offer) (s : Objects.Symbol) : Except String Import := do
  need (s.binding == 1 && s.value == 0 && s.size == 0) "expected a strong undefined symbol"
  let (name,request) ← spelling s.name
  need (request.all (·.hidden)) "default version on an import"
  let some imp := scope.find? (fun imp => imp.name == name &&
    match request with
    | none => !imp.hidden
    | some v => imp.version == some v.name) | throw "unresolved import"
  need (imp.version.all versionNameOk) "invalid provider version"
  need (s.kind == 0 || s.kind == imp.kind) "import type mismatch"
  return imp.toImport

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

/-- A bare spelling and an explicit request for its default version
can select the same row. Other versions retain distinct slot numbers. -/
def importSlots (resolved : List Import) (refs : List Reference) :
    Except String (List Import × List Reference) := do
  need (resolved.indexed.all fun (i,_) => refs.any (·.sym == i+1)) "unused undefined name"
  let imports := resolved.eraseDups
  let refs ← refs.mapM fun r => do
    let some imp := resolved[r.sym-1]? | throw "missing resolved import"
    return {r with sym := imports.idxOf imp + 1}
  return (imports,refs)

end LinkReference.Dynamic
