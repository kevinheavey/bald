import LinkPicFixed
import LinkPicSharing

/-! Match the same empty-range conventions as ordinary static ELF.
Every attempt rechecks the declarations, loads, fields and GOT slots. -/
namespace LinkReference.Pic.Fixed
open LinkObjects Relr.Elf

def verify (src : Resolution) (b : ByteArray) (relax stripped : Bool) :=
  let names := src.supplied.map (·.name.bytes) ++ src.groups.map (·.edge.name.bytes)
  Audit.SharingCheck.audit src.job names b relax stripped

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
    throw reason

end LinkReference.Pic.Fixed
