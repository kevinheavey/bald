import LinkReferenceDynamicVersionScript

/-! GNU version definitions and requirements. A shared object can both
define several aliases and require versions from other objects. -/
namespace LinkReference.Dynamic
open Relr.Dynamic (Version)

structure Export extends Relr.Elf.Objects.Symbol where
  version : Option Version
  hiddenGlobal : Bool

def Export.nondefault (e : Export) := e.hiddenGlobal || e.version.any (·.hidden)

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

def names (v : Versions) := v.definitions ++ v.required.map Prod.snd

def hiddenGlobals (v : Versions) := if v.names.isEmpty then [] else v.globals

def Agrees (v : Versions) (o : Relr.Dynamic.Dso) :=
  v.tableMatches o ∧ o.vers.hiddenGlobals = v.hiddenGlobals

instance (v o) : Decidable (Agrees v o) := by
  unfold Agrees
  infer_instance

end Versions

end LinkReference.Dynamic
