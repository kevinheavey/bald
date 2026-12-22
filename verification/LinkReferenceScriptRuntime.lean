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
  {s.row with flags := s.placed.group.first.flags &&& 0x487}

def view (s : OutputSection) : Mir.Section :=
  let r := row s
  ⟨r.flags,r.addr,s.placed.group.load.getD r.addr,r.file,r.size,r.alignment,r.zeroFill,true⟩

def header (os : List OutputSection) : Option Mir.Header := do
  let h ← Mir.layout false (os.map view)
  -- Pure NOBITS can have alignment far greater than the file size.
  return if h.filesz == 0 then {h with offset := h.vaddr % h.align} else h

def size (j : Job) (p : Plan j.parts) :=
  ScriptLayout.headerSize ((runs p.groups).length + (ScriptLayout.auxiliary j.parts + j.propertyCount))

def body (j : Job) (p : Plan j.parts) := up (size j p + j.propertyBytes.length)

/-- Keep every LOAD page congruent. An over-aligned template might
require a further whole-page shift of the file image. This changes
neither its addresses nor the value of SIZEOF_HEADERS. -/
def disk (j : Job) (p : Plan j.parts) :=
  let start := body j p
  let os := (allocate (origin+start) start (runs p.groups)).flatMap Region.outputs
  match header os with
  | none => start
  | some h => start + ((h.vaddr + h.align - h.offset % h.align) % h.align)

@[inline] def regions (j : Job) (p : Plan j.parts) := allocate (origin+body j p) (disk j p) (runs p.groups)
@[inline] def outputs (j : Job) (p : Plan j.parts) := (regions j p).flatMap Region.outputs
@[inline] def slots (j : Job) (p : Plan j.parts) := (outputs j p).indexed.flatMap members
@[inline] def template (j : Job) (p : Plan j.parts) := header (outputs j p)
@[inline] def fileEnd (j : Job) (p : Plan j.parts) := extent true (origin+body j p) (disk j p) (runs p.groups)
@[inline] def endAt (j : Job) (p : Plan j.parts) := extent false (origin+body j p) (disk j p) (runs p.groups)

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

/-- Both automatic and declared LOADs must publish the very same
TLS and unwind views used to lower the relocations. -/
def ValidAt (j : Job) (os : List OutputSection) : Prop :=
  (header os).isSome = j.parts.any (fun x => isTls x.flags) ∧
  (∀ s ∈ os, s.placed.group.requested = some s.placed.addr ∧
    ∀ x ∈ s.placed.group.parts, isTls x.flags = isTls s.placed.group.first.flags) ∧
  (ScriptFrames.index os).isSome = j.parts.any ScriptLayout.frameIndex ∧
  ∀ h ∈ header os, h.filesz ≤ h.memsz ∧ 0 < h.align ∧
    h.vaddr % h.align = h.offset % h.align ∧ ∀ s ∈ os, Fits h s

instance (j : Job) (os : List OutputSection) : Decidable (ValidAt j os) := by
  unfold ValidAt
  infer_instance

def Valid (j : Job) (p : Plan j.parts) : Prop :=
  (disk j p % page = 0 ∧ ∀ r ∈ regions j p, r.program.SafeTail) ∧ ValidAt j (outputs j p)

instance (j : Job) (p : Plan j.parts) : Decidable (Valid j p) := by
  unfold Valid
  infer_instance

def tlsProgram (h : Mir.Header) : Program :=
  ⟨⟨7,h.offset,h.vaddr,h.filesz,h.memsz⟩,4,h.align,h.paddr⟩

def programs (j : Job) (p : Plan j.parts) : List Program :=
  [Program.linear ⟨1,0,origin,body j p,body j p⟩ 4 page] ++
  (regions j p).map (fun s => s.program) ++
  (template j p).toList.map tlsProgram ++
  (ScriptFrames.index (outputs j p)).toList.map ScriptFrames.program ++ [Program.linear ⟨0x6474e551,0,0,0,0⟩ 6 16] ++
  propertyPrograms j.propertyBytes (size j p)

def tablesAt (j : Job) (os : List OutputSection) (off last : Nat) : OutputTables :=
  let base := ((header os).map Mir.Header.vaddr).getD 0
  let syms := (sectionLabels j (os.indexed.flatMap members)).map (Tls.publish base) ++
    absolutes j ++ j.options.definitions.map (assignedLabel j)
  let locals := syms.filter fun s => s.info < 16
  let globals := uniqueGlobals (syms.filter fun s => s.info ≥ 16)
  ⟨os.map (fun s => {row s with link := linkIndex os 0 s}) ++ propertySections j.propertyBytes off,
    ⟨[],0,0,0,0,0⟩ :: (locals ++ globals),locals.length+1,last,[]⟩

def tables (j : Job) (p : Plan j.parts) := tablesAt j (outputs j p) (size j p) (fileEnd j p)

def layoutAt (j : Job) (os : List OutputSection) : Layout :=
  (os.indexed.flatMap members).map Slot.base ++ j.absoluteBases

def layout (j : Job) (p : Plan j.parts) := layoutAt j (outputs j p)

def imageAt (j : Job) (os : List OutputSection) (ph : List Program)
    (off first last : Nat) (frames : ScriptFrames.Data) : Image :=
  let l := layoutAt j os
  let tp := ((header os).map Mir.threadPointer).getD 0
  let parts := j.parts.filter fun x => !x.block.unwind
  let blocks := parts.map (Tls.lowerBlock (lookup j.source.input) tp ∘ Part.block) ++ frames.blocks
  let t := tablesAt j os off last
  let count := t.count
  let hdr := elfHeader t.osabi (target l j.start) ph.length t.shoff count
  let cells := ph.indexed.flatMap fun (i,d) => programCells (64+i*56) d
  let dir : Directory := ⟨first,last,t.shoff,count,hdr ++ cells ++ literalCells off j.propertyBytes,t.cells,
    ScriptFill.padding os (os.indexed.flatMap members)⟩
  ⟨{j.source with blocks, gc := false},l,dir,frames.ranges⟩

def image (j : Job) (p : Plan j.parts) (frames : ScriptFrames.Data) : Image :=
  imageAt j (outputs j p) (programs j p) (size j p) (body j p) (fileEnd j p) frames

def place (j : Job) (src : String) (rs : List Frames.Record) : ResultOf Image := do
  let some p := ScriptLayout.plan src j (ScriptLayout.auxiliary j.parts)
    | throw "unsupported runtime script"
  need (decide (Valid j p)) "invalid script placement or non-linear TLS template"
  let frames ← ScriptFrames.render (outputs j p) (layout j p) rs
  let x := image j p frames
  need (endAt j p < 2^47 && 56*(programs j p).length ≤ 65536 && x.dir.shnum < 2^32 &&
    x.dir.size ≤ Relr.Mapping.limit) "runtime image too large"
  return x

end Scripted
end LinkReference.Runtime
