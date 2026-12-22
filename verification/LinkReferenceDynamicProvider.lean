import LinkReferenceDynamicImports
import DynRuntimeElf

/-! Indirect functions are offered to regular callers as functions.
Retain the original type in the decoded library so that runtime lookup
can distinguish a resolver from a callable address. -/
namespace LinkReference.Dynamic.Provider
open Relr.Elf Relr.Dynamic

def image (o : Dso) : Mixed.Image :=
  ⟨o.src,o.dir,o.raw,o.vers,o.directoryRead,o.symbolsRead,o.versionsRead,o.hashes⟩

def executable (o : Mixed.Image) (p n : Nat) :=
  p != 0 && o.src.bias+p+max 1 n ≤ 2^64 && Runtime.permission o p (max 1 n) 0 &&
    (Relr.Mapping.mapRange o.dir.ss o.src.bytes.size p (max 1 n)).isSome

def valid (o : Mixed.Image) (i : Nat) (r : DynSym) :=
  if r.info%16 == 10 then
    r.shndx > 0 && r.shndx < 0xff00 && executable o r.value (o.size i) &&
    validRow o.src o.dir o.ver i {r with info := r.info-8}
  else validRow o.src o.dir o.ver i r

def resolvers (o : Mixed.Image) (rs : List Runtime.Record) :=
  rs.all fun r => r.kind != 37 || (r.index == 0 && executable o r.addend 1)

structure Library where
  file : Mixed.Image
  indirect : Bool

def read (src : Source) : Except String Library := do
  match readLibrary src with
  | .ok d => return ⟨image d,false⟩
  | .error e =>
    need (src.machine == 62 && src.elfType == 3) "expected x86-64 shared library"
    let o ← Mixed.image src
    need (!o.dir.pie) "executable dependency"
    let rs ← Runtime.records o
    need (o.raw.any (·.info%16 == 10) || rs.any (·.kind == 37)) e
    immutableLookup src o.dir o.raw.length
    need (validTags 62 true o.dir.ts && o.raw.indexed.all fun (i,s) => valid o i s)
      "invalid indirect provider"
    need (resolvers o rs) "invalid IRELATIVE resolver"
    return ⟨o,true⟩

def offersOf (o : Mixed.Image) : List Offer :=
  ((symbolsOf o.src o.dir o.ver o.raw).zip o.raw).filterMap fun (s,r) =>
    if publicRow s && r.shndx < 0xff00 then
      let k := r.info%16
      some ⟨⟨s.name,if k == 10 then 2 else k,o.dir.soname,s.versionName⟩,s.hiddenVersion⟩
    else none

end LinkReference.Dynamic.Provider
