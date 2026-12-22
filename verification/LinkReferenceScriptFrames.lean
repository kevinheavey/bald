import LinkReferenceUnwind
import LinkReferenceInput

/-! Compact the live x86-64 FDE inventory before evaluating a script.
Place the two fixed-size outputs independently, then encode relative
pointers from those addresses. -/
namespace LinkReference.Runtime.ScriptFrames
open LinkObjects LinkPlan LinkResolve Relr.Elf Packing

def width (rs : List Frames.Record) :=
  Cfi.cie.length + (rs.map fun r => 16+r.instructions.length).sum + 4

def part (obj : Object) (id : Nat) (label : String) (align size : Nat) : Part :=
  ⟨⟨obj,id,[],true,true,[],none⟩,size,2,false,LinkReserved.ascii label,align,[],0,[],false,none⟩

def retain (ps : List Part) (rs : List Frames.Record) :=
  rs.filter fun r => ps.any fun p => p.block.id == r.code

structure Input where
  job : Job
  records : List Frames.Record

/-- Do not reuse a discarded input address as a target. Fresh IDs make
a stale relocation to the old frame section fail the coverage check. -/
def reserve (j : Job) (files : List ByteArray) : ResultOf Input := do
  let (frames,ps) := j.parts.partition (·.block.unwind)
  let first :: _ := frames | return ⟨j,[]⟩
  let rs := retain ps (← frames.mapM (Frames.read files)).flatten
  if rs.isEmpty then return ⟨{j with parts := ps},[]⟩
  let id := LinkIndex.stride * (files.length+1)
  let a := part first.block.object id ".eh_frame" 8 (width rs)
  let b := part first.block.object (id+1) ".eh_frame_hdr" 4 (12+8*rs.length)
  need (a.size < 2^31 && b.size < 2^31 && belongs j.source a.block &&
    belongs j.source b.block) "invalid frame reservation"
  return ⟨{j with parts := ps ++ [a,b]},rs⟩

def index (os : List OutputSection) :=
  os.find? fun s => ScriptLayout.frameIndex s.placed.group.first

def program (s : OutputSection) : Program :=
  let n := s.placed.stop-s.placed.addr
  ⟨⟨0x6474e550,s.file,s.placed.addr,n,n⟩,4,s.placed.group.align,s.placed.group.load.getD s.placed.addr⟩

structure Data where
  blocks : List Block := []
  ranges : List Unwind.Span := []

def whole (g : Packing.Group) :=
  g.first.block.unwind && g.name == g.first.name && g.rest.isEmpty &&
    g.padding.all (· == 0)

def complete (s : OutputSection) :=
  whole s.placed.group && s.placed.stop == s.placed.addr+s.placed.group.first.size

def block (b : ByteArray) (start : Nat) (p : Part) : Block :=
  let sites := (List.range p.size).map fun i =>
    Site.mk p.block.id i .literal none (bytes b (start+i)) false
  {p.block with sites}

def render (os : List OutputSection) (l : Layout) (rs : List Frames.Record) :
    ResultOf Data := do
  if rs.isEmpty then return {}
  let some a := os.find? (fun s => isUnwind s.placed.group.first.name)
    | throw "missing scripted frame section"
  let some b := index os | throw "missing scripted frame index"
  need (complete a && complete b) "expected separate, unpadded .eh_frame and .eh_frame_hdr"
  let live := rs.filterMap (Frames.retain l)
  need (live.length == rs.length) "lost scripted frame target"
  let enc ← Frames.encodeGroups a.placed.addr 0 [⟨Cfi.cie,live⟩] (some b.placed.addr)
  need (a.placed.group.first.size == enc.records && b.placed.group.first.size == enc.table)
    "unstable scripted frame sizes"
  let some data := Cell.pack (enc.records+enc.table) enc.cells | throw "invalid frame encoding"
  return ⟨[block data 0 a.placed.group.first,block data enc.records b.placed.group.first],
    live.map Frames.Live.span⟩

end LinkReference.Runtime.ScriptFrames
