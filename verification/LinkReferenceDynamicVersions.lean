import LinkReferenceDynamicVersionScript

/-! GNU version definitions and requirements. A shared object can both
define several aliases and require versions from other objects. -/
namespace LinkReference.Dynamic
open Relr.Dynamic (Version)

structure Export extends Relr.Elf.Objects.Symbol where
  version : Option Version
  hiddenGlobal : Bool

def Export.nondefault (e : Export) := e.hiddenGlobal || e.version.any (·.hidden)

/-- A single trailing @ on a definition requests the hidden form of
VER_NDX_GLOBAL. It has no name in Verdef and is never a default alias. -/
def definitionName (raw : Name) : Except String (Name × Option Version × Bool) := do
  match raw.splitOn 64 with
  | [base,[]] =>
    Relr.Elf.need (!base.isEmpty) "missing hidden global name"
    return (base,none,true)
  | _ =>
    let (base,v) ← spelling raw
    return (base,v,false)

/-- Preserve each alias as a distinct dynamic row. At most one can
be the default for unqualified references to any given name. -/
def exportsOf (defs : List Relr.Elf.Objects.Symbol) (fallback : Option Name)
    (script : VersionScript := {}) :
    Except String (List Export) := do
  let rows ← defs.mapM fun s => do
    let (name,v,marked) ← definitionName s.name
    if marked then return Export.mk {s with name := name} none true
    Relr.Elf.need (!script.active || v.all (fun x => script.nodes.any (·.name == x.name)))
      "symbol names an undeclared version"
    let (hidden,version) := script.assign name v fallback
    return Export.mk {s with name := name, other := if hidden then 2 else s.other} version false
  let defaults := rows.filter fun s => !s.nondefault
  Relr.Elf.need (decide (defaults.map (·.name)).Nodup) "multiple default definitions"
  Relr.Elf.need (decide (rows.map fun s => (s.name,s.version.map Version.name)).Nodup)
    "duplicate versioned definition"
  return rows

structure Versions where
  imports : List Import
  exports : List (Option Version)
  nodes : List VersionNode
  globals : List Nat
  bare : List (Name × Name)

namespace Versions

/-- A COPY defines storage but takes its name from Verneed. -/
def used (v : Versions) := v.exports.filterMap fun x =>
  x.bind fun a => if a.provider.isNone then some a.name else none

def definitions (v : Versions) := (v.nodes.map VersionNode.name ++ v.used).eraseDups

def catalog (v : Versions) := v.definitions.map fun n =>
  let d := (v.nodes.find? (·.name == n)).getD ⟨n,[],false⟩
  {d with weak := d.weak && !v.used.contains n}

def readNodes (t : Relr.Dynamic.VersionTable.Pool) :=
  t.aliases.filterMap fun a =>
    if a.provider.isSome then none else some (a.index,VersionNode.mk a.name a.parents a.weak)

def tableMatches (v : Versions) (o : Relr.Dynamic.Dso) :=
  let t := Relr.Dynamic.VersionTable.pool o.src.bytes o.dir.ss o.dir.ts o.dir.strs o.raw.length
  t.toOption.map readNodes = some (v.catalog.indexedFrom 2)

instance (v o) : Decidable (tableMatches v o) := by
  unfold tableMatches
  infer_instance

def required (v : Versions) := (v.imports.filterMap Import.requirement ++ v.bare).eraseDups

def providers (v : Versions) := (v.required.map Prod.fst).eraseDups

def names (v : Versions) := v.definitions ++ v.required.map Prod.snd

def hiddenGlobals (v : Versions) := if v.names.isEmpty then [] else v.globals

def Agrees (v : Versions) (o : Relr.Dynamic.Dso) :=
  v.tableMatches o ∧ o.vers.hiddenGlobals = v.hiddenGlobals

instance (v o) : Decidable (Agrees v o) := by
  unfold Agrees
  infer_instance

def entries (v : Versions) : List (Option Version) :=
  [none] ++ (v.imports.map fun i => i.version.map fun n => Version.mk n false (some i.provider)) ++
    v.exports

def number (v : Versions) (pair : Name × Name) :=
  2 + v.definitions.length + v.required.idxOf pair

def indices (v : Versions) : List Nat :=
  [0] ++ (v.imports.map fun i => (i.requirement.map v.number).getD 1) ++
    v.exports.indexed.map fun (k,x) => match x with
      | none => if v.globals.contains (v.imports.length+1+k) then 0x8001 else 1
      | some a => match a.provider with
        | some provider => v.number (provider,a.name)
        | none => 2 + v.definitions.idxOf a.name + if a.hidden then 0x8000 else 0

private def records (strings : List Name) (p i : Nat) : List VersionNode → List Cell
  | [] => []
  | node :: rest =>
    let names := node.name :: node.parents
    let size := 20+8*names.length
    let flags := if i == 1 then 1 else if node.weak then 2 else 0
    let parentRows := names.indexed.flatMap fun (j,n) =>
      let q := p+20+8*j
      [Cell.mk q 4 (offset n strings),⟨q+4,4,if j+1 == names.length then 0 else 8⟩]
    [⟨p,2,1⟩,⟨p+2,2,flags⟩,⟨p+4,2,i⟩,⟨p+6,2,names.length⟩,
     ⟨p+8,4,Relr.Dynamic.VersionTable.hash node.name⟩,⟨p+12,4,20⟩,⟨p+16,4,if rest.isEmpty then 0 else size⟩] ++
      parentRows ++ records strings (p+size) (i+1) rest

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
  let defs := if v.definitions.isEmpty then [] else
    let names := VersionNode.mk soname [] false :: v.catalog
    [Chunk.mk ".gnu.version_d" 0x6ffffffd 2 8 0 ".dynstr" names.length
      (records strings 0 1 names)]
  let reqs := if v.providers.isEmpty then [] else
    [Chunk.mk ".gnu.version_r" 0x6ffffffe 2 8 0 ".dynstr" v.providers.length
      (v.needs strings 0 v.providers)]
  [⟨".gnu.version",0x6fffffff,2,2,2,".dynsym",0,
    v.indices.indexed.map fun (i,x) => ⟨2*i,2,x⟩⟩] ++ defs ++ reqs

def tags (v : Versions) (m : Map) : List (Nat × Nat) :=
  if v.names.isEmpty then [] else
  [(0x6ffffff0,addr m ".gnu.version")] ++
  (if v.definitions.isEmpty then [] else
    [(0x6ffffffc,addr m ".gnu.version_d"),(0x6ffffffd,1+v.definitions.length)]) ++
  (if v.providers.isEmpty then [] else
    [(0x6ffffffe,addr m ".gnu.version_r"),(0x6fffffff,v.providers.length)])

end Versions
end LinkReference.Dynamic
