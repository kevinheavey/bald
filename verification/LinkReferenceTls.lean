import LinkReferenceElf
import DynTlsLayoutMir

/-! Pack live TLS contributions separately from ordinary loads.
The template is one linear file range followed by a zero tail.
Use the same section walk and variant-II rounding as the ELF backend. -/
namespace LinkReference.Tls
open LinkObjects LinkPlan LinkLayout LinkResolve Relr.Dynamic.TlsLayout

structure Slot where
  part : Part
  pos : Nat
  file : Nat

def Slot.base (s : Slot) : Base := ⟨s.part.block.id,origin+s.pos,s.file⟩
def Slot.stop (s : Slot) := s.pos + s.part.size
def Slot.row (s : Slot) : AllocSection :=
  ⟨s.part.name,s.part.zeroFill,s.part.flags &&& 0x407,s.base.address,
    s.file,s.part.size,max 1 s.part.alignment,none,.input false,0⟩

def align (x a : Nat) := Packing.roundTo a x

def pack (pos file : Nat) : Nat → List Part → List Slot
  | _, [] => []
  | cursor, p :: ps =>
    let off := align cursor (max 1 p.alignment)
    ⟨p,pos+off,file+off⟩ :: pack pos file (off+p.size) ps

def granularity (ps : List Part) := (ps.map Part.alignment).foldl max page

/-- Initialized storage precedes the zero tail. -/
abbrev arranged (ps : List Part) := ps.filter (fun p => !p.zeroFill) ++ ps.filter Part.zeroFill

/-- A TLS block can require stricter alignment than the load page.
Align the file offset independently of the image base. A pure NOBITS
block has no file extent, so offset zero needs no padding. -/
def template (body : Nat) (ps : List Part) : List Slot :=
  let a := granularity ps
  let pos := align (origin+body) a - origin
  let file := align (if ps.all Part.zeroFill then 0 else body) a
  pack pos file 0 (arranged ps)

def view (s : Slot) : Mir.Section :=
  ⟨s.part.flags,s.base.address,s.base.address,s.file,s.part.size,
    max 1 s.part.alignment,s.part.zeroFill,true⟩

def header (xs : List Slot) := Mir.layout false (xs.map view)

def programs (h : Mir.Header) : List Program :=
  [Program.linear ⟨1,h.offset,h.vaddr,h.filesz,h.memsz⟩ 6 (max page h.align),
   Program.linear ⟨7,h.offset,h.vaddr,h.filesz,h.memsz⟩ 4 h.align]

/-- STT_TLS values in the executable are offsets from the start of
the module's block, not addresses of the template in the file image. -/
def publish (base : Nat) (s : Symbol) :=
  if s.info % 16 == 6 then { s with value := s.value - base } else s

/-- The same field writer checks signed 32-bit representability after
subtracting TP. Keep the original key, so GC still sees the dependency. -/
def lower (resolve : Resolve) (tp : Nat) (a : Site) : Site :=
  if !a.kind.isSize && (a.key.bind resolve).any (fun d => d.kind == 6) then
    { a with addend := signed64 (a.addend - tp) }
  else a

def lowerBlock (resolve : Resolve) (tp : Nat) (b : Block) :=
  { b with sites := b.sites.map (lower resolve tp) }

end LinkReference.Tls
