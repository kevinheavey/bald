import LinkPicGot
import LinkReferenceNoteAudit

/-! Infer address candidates from the entry point or named sections. An
unrelaxed PC-relative use identifies a slot, whose *contents* identify
a definition. For a direct use the displacement already identifies the
definition. None of these candidates is trusted by the audit. -/
namespace LinkReference.Pic.Audit
open LinkObjects LinkObjects.Hints LinkPlan LinkLayout Relr.Elf Relr.Mapping

private def hint (j : Job) (b : ByteArray) (ps : List Segment) (known : Addresses)
    (p : Part) (us : List Use) (a : Site) : Option (Nat × Nat) := do
  -- A large-model offset is relative to the GOT base. It cannot
  -- independently supply a candidate address for an anonymous input.
  guard ((p.got.lookup a.offset).isNone || a.kind == .pc32 || a.kind == .pc64)
  if !keeps us a then
    return ← Hints.follow j b ps known a
  let d ← a.key.bind (LinkResolve.lookup j.source.input)
  guard (known.lookup d.sectionId).isNone
  let owner ← known.lookup a.owner
  let slot ← Hints.recover b ps a owner 0
  let value ← word b 8 ps slot
  guard (d.value ≤ value)
  return (d.sectionId,value - d.value)

def discover (j : Job) (b : ByteArray) (ps : List Segment) (relax : Bool) :
    Nat → Addresses → Addresses
  | 0, known => known
  | n+1, known =>
    let more := j.parts.flatMap fun p =>
      let us := uses j relax p
      p.block.sites.filterMap (hint j b ps known p us)
    if more.isEmpty then known else discover j b ps relax n (more.eraseDups ++ known)

def fromLabels (j : Job) (provided : List (List Nat)) (b : ByteArray) (relax pie : Bool) : ResultOf Layout := do
  let notes ← NoteAudit.hints j b false (if pie then 3 else 2)
  placementsFollowing j provided b pie (fun ps => discover j b ps relax) notes

/-- Notes need no incoming edge. Seed their mapped records alongside the
entry, then follow as many edges as there are live parts. -/
def fromEntry (j : Job) (b : ByteArray) (relax : Bool) : ResultOf Layout := do
  let ps := segments b
  let notes ← NoteAudit.hints j b true
  let follow := discover j b ps relax j.parts.length
  let seed := Stripped.seed j b ++ notes ++ j.options.hints ++ Stripped.scripted j b
  let some xs := StartupAudit.extend j b ps follow (follow seed)
    | throw "cannot recover PIC startup fragments"
  let some bases := j.parts.mapM (Stripped.base ps xs)
    | throw "cannot locate every PIC contribution from the entry point"
  return bases ++ j.absoluteBases

end LinkReference.Pic.Audit
