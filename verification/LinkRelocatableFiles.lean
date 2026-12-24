import LinkRelocatable
import LinkFinishStage

/-! The output of `-r`, with the metadata options applied. -/
namespace LinkRelocatable
open LinkObjects Relr.Elf LinkEdit LinkFinish

/-- Local symbols can go if nothing refers to them. -/
def trim (d : Discard) (o : Object) : Object := Id.run do
  let mut used := Array.replicate o.symbols.size false
  for s in o.sections do
    for r in s.relocs do used := used.set! r.sym true
    if let some (_,sig,_) := s.group then used := used.set! sig true
  let mut place := #[]
  let mut kept := #[]
  for h : i in [:o.symbols.size] do
    let s := o.symbols[i]
    let keep : Bool := i == 0 || used[i]! || (keepSymbol d s && s.kind != 3 && !(s.isLocal && s.name.isEmpty))
    place := place.push (if keep then kept.size else 0)
    if keep then kept := kept.push s
  return {o with
    symbols := kept
    sections := o.sections.map fun s => {s with
      relocs := s.relocs.map fun r => {r with sym := place.getD r.sym 0}
      group := s.group.map fun (w,sig,ms) => (w,place.getD sig 0,ms)}}

def pack (o : Object) : ResultOf Object := do
  return {o with sections := ← o.sections.mapM fun s => do
    if s.allocated then return s
    let e ← compressed ⟨s.name,s.kind,s.flags,s.align,s.stride,0,0,s.data⟩
    pure {s with flags := e.flags, align := e.align, data := e.data, size := e.data.size}}

/-- Expanded debug sections can share an output section. -/
def prepare (strip : Strip) (o : Object) : ResultOf Object := do
  let o := {o with sections := ← o.sections.mapM fun s => if s.allocated then pure s else expand s}
  if strip == .nothing then return o
  o.drop fun i => (o.sections[i]?).any fun s => !s.allocated && isDebug s.name

def finished (o : Options) (names : Array String) (os : Array Object) : ResultOf ByteArray := do
  let x ← link names (← os.mapM (prepare o.strip))
  let x := trim (if o.strip == .all then .all else o.discard) (← x.object.mergeFrames)
  let x ← if o.compress then pack x else pure x
  let x := {x with sections := x.sections ++ o.package.toArray.map fun text =>
    let data := packageNote x.format text
    {name := ascii ".note.package", kind := 7, flags := 2, align := 4, stride := 0, size := data.size, data}}
  LinkEdit.encode x

def run (o : Options) (known : ByteArray → String) (files : List ByteArray) : ResultOf ByteArray := do
  if o.map.isSome then throw "-Map is unsupported with -r"
  if o.buildId.isSome then throw "--build-id is unsupported with -r, name the final output instead"
  let names := files.map known
  let os ← (files.zip names).mapM fun (b,name) => (LinkEdit.decode b).mapError fun e => s!"{name}: {e}"
  finished o names.toArray os.toArray

end LinkRelocatable
