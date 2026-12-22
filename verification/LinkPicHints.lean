import LinkPicGot
import LinkReferenceNoteAudit

/-! Infer address candidates from the entry point or named sections. An
unrelaxed PC-relative use identifies a slot, whose *contents* identify
a definition. For a direct use the displacement already identifies the
definition. None of these candidates is trusted by the audit. -/
namespace LinkReference.Pic.Audit
open LinkObjects LinkObjects.Hints LinkPlan LinkLayout Relr.Elf Relr.Mapping

/-- The slot of a thread-local variable holds its distance from the
thread pointer `tp`. -/
private def hint (resolve : Resolve) (tp : Option Nat) (addr : Nat → Option Nat) (b : ByteArray) (ps : List Segment)
    (p : Part) (us : List Use) (a : Site) : Option (Nat × Nat) := do
  -- A large-model offset is relative to the GOT base. It cannot
  -- independently supply a candidate address for an anonymous input.
  -- A module offset can, once it is lowered against the TLS template.
  guard ((p.got.lookup a.offset).isNone || a.kind == .pc32 || a.kind == .pc64 ||
    (tp.isSome && (p.got.lookup a.offset).any moduleOffset))
  if !keeps us a then
    return ← Hints.followFrom resolve addr b ps a
  let d ← a.key.bind resolve
  guard (addr d.sectionId).isNone
  let owner ← addr a.owner
  let slot ← Hints.recover b ps a owner 0
  let stored ← word b 8 ps slot
  let value := match tp with
    | some tp => if d.kind == 6 then (stored+tp) % 2^64 else stored
    | none => stored
  guard (d.value ≤ value)
  return (d.sectionId,value - d.value)

def discover (j : Job) (b : ByteArray) (ps : List Segment) (relax : Bool) :=
  rounds fun known =>
    let read := hint (LinkResolve.lookup j.source.input) j.threadPointer (fun k => known.lookup k) b ps
    (j.parts.flatMap fun p =>
      p.block.sites.filterMap (read p (uses j relax p))).eraseDups

/-- Share the winners and the instruction decisions across rounds.
The first candidate for an address wins, including on conflicting input.
Placement and field validation still check every use. -/
private def indexed (j : Job) (b : ByteArray) (ps : List Segment) (relax : Bool) :=
  let selected := (LinkResolve.winners j.source.input).find
  let parts := j.parts.map fun p => (p,uses j relax p)
  rounds fun known =>
    let t := addresses known
    let read := hint selected j.threadPointer (fun k => t[k]?) b ps
    (parts.flatMap fun x => x.1.block.sites.filterMap (read x.1 x.2)).eraseDups

@[csimp] theorem discover_indexed : discover = indexed := by
  funext j b ps relax
  simp only [discover,indexed,LinkResolve.winners,addresses_lookup,List.flatMap_map]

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
