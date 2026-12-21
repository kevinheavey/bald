import LinkReferenceScriptFrames
import LinkReferenceTls

/-! Runtime metadata describes the same packed LOADs as the script.
TLS sections may share a writable LOAD with ordinary data, but the
template must be a linear initialized image followed by a zero tail. -/
namespace LinkReference.Runtime
open LinkObjects LinkPlan LinkResolve Relr.Elf Packing Relr.Dynamic.TlsLayout

structure Image where
  source : Source
  placement : Layout
  dir : Directory
  ranges : List Unwind.Span

namespace Scripted

def row (s : OutputSection) : AllocSection :=
  {s.row with flags := s.placed.group.first.flags &&& 0x407}

def view (s : OutputSection) : Mir.Section :=
  let r := row s
  ⟨r.flags,r.addr,r.addr,r.file,r.size,r.alignment,r.zeroFill,true⟩

def header (os : List OutputSection) : Option Mir.Header := do
  let h ← Mir.layout false (os.map view)
  -- Pure NOBITS can have alignment far greater than the file size.
  return if h.filesz == 0 then {h with offset := h.vaddr % h.align} else h

def size (p : Plan ps) :=
  ScriptLayout.headerSize ((runs p.groups).length + ScriptLayout.auxiliary ps)

def body (p : Plan ps) := up (size p)

/-- Keep every LOAD page congruent. An over-aligned template might
require a further whole-page shift of the file image. This changes
neither its addresses nor the value of SIZEOF_HEADERS. -/
def disk (p : Plan ps) :=
  let start := body p
  let os := (allocate (origin+start) start (runs p.groups)).flatMap Region.outputs
  match header os with
  | none => start
  | some h => start + ((h.vaddr + h.align - h.offset % h.align) % h.align)

@[inline] def regions (p : Plan ps) := allocate (origin+body p) (disk p) (runs p.groups)
@[inline] def outputs (p : Plan ps) := (regions p).flatMap Region.outputs
@[inline] def slots (p : Plan ps) := (outputs p).indexed.flatMap members
@[inline] def template (p : Plan ps) := header (outputs p)
@[inline] def fileEnd (p : Plan ps) := extent true (origin+body p) (disk p) (runs p.groups)
@[inline] def endAt (p : Plan ps) := extent false (origin+body p) (disk p) (runs p.groups)

def Fits (h : Mir.Header) (s : OutputSection) : Prop :=
  if isTls s.placed.group.first.flags then
    h.vaddr ≤ s.placed.addr ∧ s.placed.stop ≤ h.vaddr + h.memsz ∧
    s.placed.group.align ∣ h.align ∧
    (if s.placed.group.zero then h.vaddr + h.filesz ≤ s.placed.addr
     else s.placed.stop ≤ h.vaddr + h.filesz ∧ s.file = h.offset + (s.placed.addr - h.vaddr))
  else s.placed.stop ≤ h.vaddr ∨ h.vaddr + h.memsz ≤ s.placed.addr

instance (h : Mir.Header) (s : OutputSection) : Decidable (Fits h s) := by
  unfold Fits
  infer_instance

def Valid (p : Plan ps) : Prop :=
  disk p % page = 0 ∧
  (template p).isSome = ps.any (fun x => isTls x.flags) ∧
  (∀ s ∈ outputs p, s.placed.group.requested = some s.placed.addr ∧
    ∀ x ∈ s.placed.group.parts, isTls x.flags = isTls s.placed.group.first.flags) ∧
  (ScriptFrames.index (outputs p)).isSome = ps.any ScriptLayout.frameIndex ∧
  ∀ h ∈ template p, h.filesz ≤ h.memsz ∧ 0 < h.align ∧
    h.vaddr % h.align = h.offset % h.align ∧ ∀ s ∈ outputs p, Fits h s

instance (p : Plan ps) : Decidable (Valid p) := by
  unfold Valid
  infer_instance

def tlsProgram (h : Mir.Header) : Program :=
  ⟨⟨7,h.offset,h.vaddr,h.filesz,h.memsz⟩,4,h.align⟩

def programs (p : Plan ps) : List Program :=
  [⟨⟨1,0,origin,body p,body p⟩,4,page⟩] ++
  (regions p).map (fun s => ⟨s.load,s.perm,page⟩) ++
  (template p).toList.map tlsProgram ++
  (ScriptFrames.index (outputs p)).toList.map ScriptFrames.program ++ [⟨⟨0x6474e551,0,0,0,0⟩,6,16⟩]

def tables (j : Job) (p : Plan j.parts) : OutputTables :=
  let base := ((template p).map Mir.Header.vaddr).getD 0
  let syms := (sectionLabels j (slots p)).map (Tls.publish base) ++
    absolutes j ++ j.options.definitions.map (assignedLabel j)
  let locals := syms.filter fun s => s.info < 16
  let globals := (syms.filter fun s => s.info ≥ 16).eraseDups
  ⟨(outputs p).map row,⟨[],0,0,0,0,0⟩ :: (locals ++ globals),locals.length+1,fileEnd p⟩

def layout (j : Job) (p : Plan j.parts) : Layout := (slots p).map Slot.base ++ j.absoluteBases

def image (j : Job) (p : Plan j.parts) (frames : ScriptFrames.Data) : Image :=
  let l := layout j p
  let tp := ((template p).map Mir.threadPointer).getD 0
  let parts := j.parts.filter fun x => !x.block.unwind
  let blocks := parts.map (Tls.lowerBlock (lookup j.source.input) tp ∘ Part.block) ++ frames.blocks
  let t := tables j p
  let count := t.allocated.length+4
  let ph := programs p
  let hdr := elfHeader t.osabi (target l j.start) ph.length t.shoff count
  let cells := ph.indexed.flatMap fun (i,d) => programCells (64+i*56) d
  let dir : Directory := ⟨body p,fileEnd p,t.shoff,count,hdr ++ cells,t.cells⟩
  ⟨{j.source with blocks, gc := false},l,dir,frames.ranges⟩

def place (j : Job) (src : String) (rs : List Frames.Record) : ResultOf Image := do
  let some p := ScriptLayout.plan src j (ScriptLayout.auxiliary j.parts)
    | throw "unsupported runtime script"
  need (decide (Valid p)) "invalid script placement or non-linear TLS template"
  let frames ← ScriptFrames.render (outputs p) (layout j p) rs
  let x := image j p frames
  need (endAt p < 2^47 && 56*(programs p).length ≤ 65536 && x.dir.shnum < 0xff00 &&
    x.dir.size ≤ Relr.Mapping.limit) "runtime image too large"
  return x

end Scripted
end LinkReference.Runtime
