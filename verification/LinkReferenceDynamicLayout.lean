import DynTlsLayoutMir
import LinkReferenceElf
import LinkReferenceDynamicFlags

/-! File offsets are also virtual addresses before rebasing. The metadata,
code and writable sections occupy disjoint page ranges. The planner
assigns addresses before filling references and sizing RELR bitmaps. -/
namespace LinkReference.Dynamic

def ascii (s : String) : Name := s.toUTF8.data.toList.map UInt8.toNat

structure Chunk where
  label : String
  kind : Nat
  flags : Nat
  align : Nat
  stride : Nat
  link : String
  info : Nat
  body : List Cell

def Chunk.size (c : Chunk) := (c.body.getLast?.map Cell.stop).getD 0

structure Spot where
  chunk : Chunk
  pos : Nat

def Spot.stop (s : Spot) := s.pos + s.chunk.size
def Spot.cells (s : Spot) := s.chunk.body.map fun c => {c with pos := s.pos+c.pos}

abbrev Map := List Spot

def addr (m : Map) (label : String) :=
  ((m.find? (·.chunk.label == label)).map Spot.pos).getD 0

def index (m : Map) (label : String) :=
  if label.isEmpty then 0 else 1 + m.findIdx (·.chunk.label == label)

def alignTo (n a : Nat) := (n+a-1)/a*a

private def place : Nat → List Chunk → Map
  | _, [] => []
  | pos, c::cs =>
    let s : Spot := ⟨c,alignTo pos c.align⟩
    s :: place s.stop cs

private def finish (start : Nat) (m : Map) := (m.getLast?.map Spot.stop).getD start

private def segment (kind flags pos size align : Nat) : Program :=
  Program.linear ⟨kind,pos,pos,size,size⟩ flags align

structure Layout where
  spots : Map
  phdrs : List Program
  shoff : Nat
  tbssSize : Nat
  bssSize : Nat
  entry : Nat
  osabi : Nat

/-- The TLS zero tail consumes no file bytes. The next writable
contribution can start at the same position as .tbss. -/
def tlsProgram (xs : Map) (tbssSize : Nat) : List Program :=
  let sections := xs.map fun s =>
    let zero := s.chunk.kind == 8
    Relr.Dynamic.TlsLayout.Mir.Section.mk s.chunk.flags s.pos s.pos s.pos
      (if zero then tbssSize else s.chunk.size) s.chunk.align zero true
  (Relr.Dynamic.TlsLayout.Mir.layout false sections).toList.map fun h =>
    Program.linear ⟨7,h.offset,h.vaddr,h.filesz,h.memsz⟩ 4 h.align

def tlsBase (m : Map) := ((m.find? (·.chunk.flags == 0x403)).map Spot.pos).getD 0

inductive HashStyle where
  | sysv | gnu | both
  deriving DecidableEq

structure OutputOptions where
  hashStyle : HashStyle := .both
  newDtags : Bool := true
  relro : Bool := false
  packRelative : Bool := false
  loader : LoaderFlags := {}
  /-- Without a DT_SONAME a library is known by the path that finds it. -/
  named : Bool := true

def Chunk.protect (c : Chunk) (now : Bool) :=
  c.flags == 0x403 || [".dynamic",".got",".data.rel.ro",".preinit_array",".init_array",
    ".fini_array"].contains c.label || (now && c.label == ".got.plt")

/-- Put the reserved words of a lazy GOT just before a page boundary.
The first deferred slot starts on the first page that remains writable.
When all slots bind at startup the entire GOT precedes the boundary. -/
private def writable (start : Nat) (cs : List Chunk) (relro now : Bool) : Map × Nat :=
  if !relro then (place start cs,0) else
  let (before,after) := cs.partition (·.protect now)
  let (got,data) := after.partition (·.label == ".got.plt")
  let fixed := place start before
  let reserved := if got.isEmpty then 0 else 24
  let stop := up (finish start fixed + reserved)
  (fixed ++ place (stop-reserved) (got ++ data),stop-start)

def layout (chunks : List Chunk) (tbssSize bssSize : Nat := 0)
    (relro now : Bool := false) : Layout :=
  let code := chunks.filter (·.flags == 6)
  let tls := chunks.filter (·.flags == 0x403)
  let pie := chunks.any (·.label == ".interp")
  let property := chunks.any (·.label == ".note.gnu.property")
  let phnum := (if code.isEmpty then 4 else 5) + (if tls.isEmpty then 0 else 1) +
    (if pie then 2 else 0) + (if chunks.any (·.label == ".eh_frame_hdr") then 1 else 0) +
    (if relro then 1 else 0) + (if property then 2 else 0)
  let head := 64 + 56*phnum
  let ro := place head (chunks.filter (·.flags == 2))
  let rxStart := up (finish head ro)
  let rx := place rxStart code
  let rwStart := up (finish rxStart rx)
  let (rw,protectedSize) := writable rwStart (tls.filter (·.kind == 1) ++ tls.filter (·.kind == 8) ++
    chunks.filter (fun c => c.flags == 3 && c.kind != 8)) relro now
  let endLoad := max (finish rwStart rw) (rwStart+protectedSize)
  -- Ordinary NOBITS occupies the end of the writable mapping. Keep
  -- alignment padding and all its bytes outside the file-backed range.
  let zero := place endLoad (chunks.filter (fun c => c.flags == 3 && c.kind == 8))
  let endMem := finish endLoad zero + bssSize
  let alloc := ro ++ rx ++ rw ++ zero
  let names := (alloc.map (·.chunk.label)) ++ [".shstrtab"]
  let str : Spot := ⟨⟨".shstrtab",3,0,1,0,"",0,literalCells 0 (pool (names.map ascii))⟩,endLoad⟩
  let startup := (ro.find? (·.chunk.label == ".interp")).toList.flatMap fun s =>
    [segment 6 4 64 (56*phnum) 8,segment 3 4 s.pos s.chunk.size 1]
  let loads := [segment 1 4 0 (finish head ro) page] ++
    (if code.isEmpty then [] else [segment 1 5 rxStart (finish rxStart rx - rxStart) page]) ++
    [Program.linear ⟨1,rwStart,rwStart,endLoad-rwStart,endMem-rwStart⟩ 6 page]
  let dyn := (rw.find? (·.chunk.label == ".dynamic")).toList.map fun s =>
    segment 2 6 s.pos s.chunk.size 8
  let eh := (ro.find? (·.chunk.label == ".eh_frame_hdr")).toList.map fun s =>
    segment 0x6474e550 4 s.pos s.chunk.size 4
  let notes := (ro.find? (·.chunk.label == ".note.gnu.property")).toList.flatMap fun s =>
    [segment 4 4 s.pos s.chunk.size 8,segment 0x6474e553 4 s.pos s.chunk.size 8]
  let protection := if relro then [segment 0x6474e552 4 rwStart protectedSize 1] else []
  ⟨alloc ++ [str],startup ++ loads ++ dyn ++ notes ++ tlsProgram rw tbssSize ++ eh ++ protection ++
    [segment 0x6474e551 6 0 0 16],alignTo str.stop 8,tbssSize,bssSize,0,0⟩

def Layout.size (l : Layout) := l.shoff + 64*(l.spots.length+1)

def Layout.cells (l : Layout) : List Cell :=
  let names := l.spots.map fun s => ascii s.chunk.label
  let ph := l.phdrs.indexed.flatMap fun (i,p) => programCells (64+56*i) p
  let sh := l.spots.indexed.flatMap fun (i,s) =>
    let c := s.chunk
    let size := if c.kind != 8 then c.size else if c.flags == 0x403 then l.tbssSize else l.bssSize
    sectionCells (l.shoff+64*(i+1)) (offset (names.getD i []) names)
      c.kind c.flags (if c.flags == 0 then 0 else s.pos) s.pos size
      (index l.spots c.link) c.info c.align c.stride
  elfHeader l.osabi l.entry l.phdrs.length l.shoff (l.spots.length+1) 3 ++ ph ++
    l.spots.flatMap Spot.cells ++ sh

def Layout.build (l : Layout) := Cell.pack l.size l.cells

def Layout.Present (l : Layout) (b : ByteArray) :=
  b.size = l.size ∧ ∀ c ∈ l.cells, Relr.Elf.number b c.pos c.width = c.val

instance (l : Layout) (b : ByteArray) : Decidable (l.Present b) := by
  unfold Layout.Present
  infer_instance

theorem built {l : Layout} {b : ByteArray} (ok : l.build = some b) : l.Present b :=
  Cell.pack_correct ok

theorem field {l : Layout} {b : ByteArray} (ok : l.Present b)
    {s : Spot} (placed : s ∈ l.spots) {c : Cell} (part : c ∈ s.chunk.body) :
    Relr.Elf.number b (s.pos+c.pos) c.width = c.val := by
  apply ok.2 {c with pos := s.pos+c.pos}
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨s,placed,List.mem_map.mpr ⟨c,part,rfl⟩⟩))

end LinkReference.Dynamic
