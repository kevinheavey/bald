import DynTlsLayoutMir
import LinkReferenceElf
import LinkReferenceDynamicFlags

/-! Chunks of output placed one after another, and the names of addresses in them. -/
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

def Spot.cells (s : Spot) := s.chunk.body.map fun c => {c with pos := s.pos+c.pos}

abbrev Map := List Spot

def addr (m : Map) (label : String) :=
  ((m.find? (·.chunk.label == label)).map Spot.pos).getD 0

def index (m : Map) (label : String) :=
  if label.isEmpty then 0 else 1 + m.findIdx (·.chunk.label == label)

def alignTo (n a : Nat) := (n+a-1)/a*a

structure Layout where
  spots : Map
  phdrs : List Program
  shoff : Nat
  tbssSize : Nat
  bssSize : Nat
  entry : Nat
  osabi : Nat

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

theorem built {l : Layout} {b : ByteArray} (ok : l.build = some b) : l.Present b :=
  Cell.pack_correct ok

theorem field {l : Layout} {b : ByteArray} (ok : l.Present b)
    {s : Spot} (placed : s ∈ l.spots) {c : Cell} (part : c ∈ s.chunk.body) :
    Relr.Elf.number b (s.pos+c.pos) c.width = c.val := by
  apply ok.2 {c with pos := s.pos+c.pos}
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨s,placed,List.mem_map.mpr ⟨c,part,rfl⟩⟩))

end LinkReference.Dynamic
