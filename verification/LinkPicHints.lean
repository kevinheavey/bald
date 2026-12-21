import LinkPicGot
import LinkReferenceStripped

/-! Infer address candidates without a section or symbol table. An
unrelaxed PC-relative use identifies a slot, whose *contents* identify
a definition. For a direct use the displacement already identifies the
definition. None of these candidates is trusted by the audit. -/
namespace LinkReference.Pic.Audit
open LinkObjects LinkObjects.Hints LinkPlan LinkLayout Relr.Elf Relr.Mapping

private def hint (j : Job) (b : ByteArray) (ps : List Segment) (known : Addresses)
    (us : List Use) (a : Site) : Option (Nat × Nat) := do
  if !us.any (fun u => u.site.offset == a.offset && u.edits.isEmpty) then
    return ← Hints.follow j b ps known a
  let d ← a.key.bind (LinkResolve.lookup j.source.input)
  guard (known.lookup d.sectionId).isNone
  let owner ← known.lookup a.owner
  let slot ← Hints.recover b ps a owner 0
  let value ← word b 8 ps slot
  guard (d.value ≤ value)
  return (d.sectionId,value - d.value)

private def discover (j : Job) (b : ByteArray) (ps : List Segment) (relax : Bool) :
    Nat → Addresses → Addresses
  | 0, known => known
  | n+1, known =>
    let more := j.parts.flatMap fun p =>
      let us := uses j relax p
      p.block.sites.filterMap (hint j b ps known us)
    if more.isEmpty then known else discover j b ps relax n (more.eraseDups ++ known)

/-- Seed the entry contribution and follow as many edges as there
are live parts. Fail closed if a contribution is unreachable. -/
def fromEntry (j : Job) (b : ByteArray) (relax : Bool) : ResultOf Layout := do
  let ps := segments b
  let xs := discover j b ps relax j.parts.length (Stripped.seed j b)
  let some bases := j.parts.mapM (Stripped.base ps xs)
    | throw "cannot locate every PIC contribution from the entry point"
  return bases ++ j.absoluteBases

end LinkReference.Pic.Audit
