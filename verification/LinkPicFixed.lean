import LinkPicSections

/-! Resolve linker-defined names for fixed x86-64 executables with
a GOT. Compute boundaries after the slots have been placed. A failed
direct relaxation can change both the number and position of slots. -/
namespace LinkReference.Pic
open LinkObjects LinkResolve Relr.Elf

def input (r : Request) : ResultOf Job := do
  need (r.options.definitions.all fun a => a.value < 2^64) "assignment outside ELF64"
  let ms ← archiveGroup r.regular.length r.archives .pic
  let rules := Packing.ScriptLayout.rules r.options
  Sequence.inspectAll rules r.regular
  let j ← parseWith r.regular ms r.gc r.options .pic
  -- A final lazy group retains its physical file slots through selection.
  Sequence.inspectAll rules (selectedMembers r.regular.length ms j.source.input)
  return j

namespace Fixed

structure Ranges where
  enabled : List SectionBounds.Edge
  ignored : List SectionBounds.Edge
  absent : List SectionBounds.Edge

def Ranges.omitted (g : Ranges) := g.ignored ++ g.absent

def ranges (r : Request) (i : Input) (ps : List Part) : Ranges :=
  let es := SectionBounds.requests r.options i ps
  let active := SectionBounds.active r i ps es
  let ignored := es.filter fun s => !active.any fun e => e.name.bytes == s.name.bytes
  ⟨active,ignored,SectionBounds.Absent.find r.options i ps es⟩

structure Resolution where
  raw : Job
  weakDynamic : Bool
  supplied : List Boundaries.Symbol
  groups : List SectionBounds.Binding
  omitted : List SectionBounds.Edge

def Resolution.job (s : Resolution) :=
  if s.weakDynamic || !s.omitted.isEmpty then
    let j := s.raw
    let defs := j.options.definitions.filter fun a =>
      !s.omitted.any (fun e => e.name.bytes == a.name.bytes) && !WeakDynamic.omitted s.weakDynamic a
    {j with options := {j.options with definitions := defs}}
  else s.raw

def direct (r : Request) : ResultOf Resolution := do
  return ⟨← input r,false,[],[],[]⟩

def loadMap (v : SectionBounds.View) (relax : Bool) (j : Job) :=
  match v with
  | .audit b _ => loads b
  | _ => programs (withGot j relax)

/-- Only a fixed image can have an absent dynamic table. First
establish which names have no provider. Then recheck the winning
files and every requested value after final GOT placement. -/
def resolve (r : Request) (relax : Bool) (v : SectionBounds.View) : ResultOf Resolution := do
  match direct r with
  | .ok s => return s
  | .error reason =>
    if r.options.script.isSome || !SectionBounds.checkable v then throw reason
    let ms ← archiveGroup r.regular.length r.archives .pic
    let (i,ps,_) ← decodeWith r.regular ms r.options .pic
    let dyn := WeakDynamic.missing r.options i
    let xs := Boundaries.missing r i ps
    let g := ranges r i ps
    if !dyn && xs.isEmpty && g.enabled.isEmpty && g.omitted.isEmpty then throw reason
    let base := WeakDynamic.supply r dyn
    let first := SectionBounds.supply base g.omitted (g.enabled.map SectionBounds.trial)
    let trial ← input (Boundaries.supply first xs [])
    let segments := loadMap v relax trial
    need (xs.all (Boundaries.defined segments)) "ELF header is not mapped"
    let groups ← Sections.bindAll v trial relax g.enabled
    let final ← input (Boundaries.supply (SectionBounds.supply base g.omitted groups) xs segments)
    need (decide ((select final.source.input).map Object.fileSlot = (select i).map Object.fileSlot))
      "linker-defined symbols changed archive selection"
    need (WeakDynamic.check v dyn) "unexpected definition of _DYNAMIC"
    let actual := loadMap v relax final
    need (xs.all fun s => Boundaries.value segments s.kind == Boundaries.value actual s.kind)
      "unstable linker-defined symbol"
    need (SectionBounds.Absent.check v g.absent) "unexpected definition of an absent section boundary"
    need (decide (Sections.Stable v final relax g.ignored groups)) "unstable section bounds"
    return ⟨final,dyn,xs,groups,g.omitted⟩

end Fixed
end LinkReference.Pic
