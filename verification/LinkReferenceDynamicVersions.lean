import LinkReferenceDynamicImports

/-! GNU version definitions and requirements. A shared object can both
define its own default version and require versions from other objects. -/
namespace LinkReference.Dynamic
open Relr.Dynamic (Version)

structure Versions where
  own : Option Name
  imports : List Import
  count : Nat

namespace Versions

def required (v : Versions) := (v.imports.filterMap Import.requirement).eraseDups

def providers (v : Versions) := (v.required.map Prod.fst).eraseDups

def names (v : Versions) := v.own.toList ++ v.required.map Prod.snd

def entries (v : Versions) : List (Option Version) :=
  [none] ++ (v.imports.map fun i => i.version.map fun n => Version.mk n false (some i.provider)) ++
    List.replicate v.count (v.own.map fun n => Version.mk n false none)

def number (v : Versions) (pair : Name × Name) :=
  2 + v.own.toList.length + v.required.idxOf pair

def indices (v : Versions) : List Nat :=
  [0] ++ (v.imports.map fun i => (i.requirement.map v.number).getD 1) ++
    List.replicate v.count (if v.own.isSome then 2 else 1)

private def definition (strings : List Name) (p i : Nat) (name : Name) : List Cell :=
  let base := i == 1
  [⟨p,2,1⟩,⟨p+2,2,if base then 1 else 0⟩,⟨p+4,2,i⟩,⟨p+6,2,1⟩,
   ⟨p+8,4,Relr.Dynamic.VersionTable.hash name⟩,⟨p+12,4,20⟩,⟨p+16,4,if base then 28 else 0⟩,
   ⟨p+20,4,offset name strings⟩,⟨p+24,4,0⟩]

private def needs (v : Versions) (strings : List Name) (p : Nat) : List Name → List Cell
  | [] => []
  | provider :: rest =>
    let reqs := v.required.filter (·.1 == provider)
    let size := 16*(1+reqs.length)
    let aux := reqs.indexed.flatMap fun (i,r) =>
      let q := p+16*(i+1)
      [Cell.mk q 4 (Relr.Dynamic.VersionTable.hash r.2),⟨q+4,2,0⟩,⟨q+6,2,v.number r⟩,
       ⟨q+8,4,offset r.2 strings⟩,⟨q+12,4,if i+1 == reqs.length then 0 else 16⟩]
    [⟨p,2,1⟩,⟨p+2,2,reqs.length⟩,⟨p+4,4,offset provider strings⟩,
     ⟨p+8,4,16⟩,⟨p+12,4,if rest.isEmpty then 0 else size⟩] ++ aux ++
      needs v strings (p+size) rest

def chunks (v : Versions) (soname : Name) (strings : List Name) : List Chunk :=
  if v.names.isEmpty then [] else
  let defs := v.own.toList.map fun n =>
    Chunk.mk ".gnu.version_d" 0x6ffffffd 2 8 0 ".dynstr" 2
      (definition strings 0 1 soname ++ definition strings 28 2 n)
  let reqs := if v.providers.isEmpty then [] else
    [Chunk.mk ".gnu.version_r" 0x6ffffffe 2 8 0 ".dynstr" v.providers.length
      (v.needs strings 0 v.providers)]
  [⟨".gnu.version",0x6fffffff,2,2,2,".dynsym",0,
    v.indices.indexed.map fun (i,x) => ⟨2*i,2,x⟩⟩] ++ defs ++ reqs

def tags (v : Versions) (m : Map) : List (Nat × Nat) :=
  if v.names.isEmpty then [] else
  [(0x6ffffff0,addr m ".gnu.version")] ++
  (if v.own.isNone then [] else [(0x6ffffffc,addr m ".gnu.version_d"),(0x6ffffffd,2)]) ++
  (if v.providers.isEmpty then [] else
    [(0x6ffffffe,addr m ".gnu.version_r"),(0x6fffffff,v.providers.length)])

end Versions
end LinkReference.Dynamic
