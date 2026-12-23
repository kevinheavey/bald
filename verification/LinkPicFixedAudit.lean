import LinkPicDirectLoad
import LinkPicSharing
import LinkReferenceEmptyAudit

/-! Match the same empty-range conventions as ordinary static ELF.
Every attempt rechecks the declarations, loads, fields and GOT slots. -/
namespace LinkReference.Pic.Fixed
open LinkObjects Relr.Elf

/-- A caller can already be located when its target still lacks a base.
Read just its opcode to select a candidate. Placement, instruction bytes
and resolved operands are all checked again after the substitution. -/
@[macro_inline] private def opcodes (j : Job) (names : List (List Nat)) (b : ByteArray) (relax stripped : Bool) :
    LinkPlan.Site → Option Nat :=
  let ps := segments b
  let known := if stripped then
      let notes := (NoteAudit.hints j b true).toOption.getD []
      let follow := Audit.discover j b ps relax j.parts.length
      let initial := follow (Stripped.seed j b ++ notes ++ j.options.hints)
      (StartupAudit.extend j b ps follow initial).getD initial
    else
      let l := (Audit.fromLabels j names b relax false).toOption.getD []
      l.map (fun x => (x.id,x.address))
  fun a => (known.lookup a.owner).bind fun owner =>
    Relr.Elf.word b 1 ps (owner+a.offset-2)

def verify (src : Resolution) (b : ByteArray) (relax stripped : Bool) : ResultOf Audit.Placement := do
  let names := src.supplied.map (·.name.bytes) ++ src.groups.map (·.edge.name.bytes)
  match Audit.SharingCheck.audit src.job names b relax stripped with
  | .ok x => return x
  | .error reason =>
    if !Stripped.bounded b then throw reason
    let opcode := opcodes src.job names b relax stripped
    let some q := DirectLoad.alternate src relax opcode | throw reason
    let .ok x := Audit.SharingCheck.audit q names b relax stripped | throw reason
    return x

def audit (r : Request) (b : ByteArray) (relax stripped : Bool) : ResultOf Audit.Placement := do
  let attempt := fun anchor => resolve {r with arrayAnchor := anchor} relax (.audit b stripped)
  let src ← attempt r.arrayAnchor
  match verify src b relax stripped with
  | .ok x => return x
  | .error reason =>
    if !src.supplied.any (fun s => (Boundaries.marker? s).isSome) then throw reason
    for anchor in [ArrayAnchor.data,.header] do
      let .ok other := attempt anchor | continue
      if let .ok x := verify other b relax stripped then return x
    if !(EmptyArrays.initial src.job.parts).isEmpty then
      if let .ok other := attempt .afterInit then
        if let .ok x := verify other b relax stripped then
          if EmptyArrays.startsAtText other.job other.supplied b x.layout then return x
    throw reason

end LinkReference.Pic.Fixed
