import DriverWriterSeparation
import DriverWriterReplays

/-! Static output before identification. The same split determines the
table stores in the queue, their bounds and their final file offsets. -/
namespace DriverReplayTail
open DriverWriters DriverWriters.Separation LinkRoutes DriverFreshZeros
open DriverJobJoin (Event joined visible)

structure Static where
  plan : Plan
  unloaded : Nat
  tail : Tail
  inputs : Pieces
  frames : Pieces
  notes : Pieces
  elf : ByteArray
  phdr : ByteArray

namespace Static
variable (s : Static)

def content : Content := ⟨stores s.inputs,stores s.notes⟩
def tables := stores (s.tail.pieces s.plan.base)
def headers := stores [(0,s.elf),(64,s.phdr)]
def queue : List Stores :=
  [s.content.inputs ++ s.content.notes,[],stores s.frames,s.tables,s.headers]
def serial : List Stores :=
  [s.content.inputs,[],stores s.frames,s.content.notes,s.tables,s.headers]

structure Checked : Prop where
  layout : DriverExtent.Checked s.plan.image s.plan.rooms
  files : s.plan.image.files s.plan.rooms = true
  split : s.plan.base = DriverExtent.base s.plan.image (s.tail.extra s.unloaded)
  extent : DriverExtent.extent s.plan.image (s.tail.extra s.unloaded) = some s.plan.size
  inputs : Placed s.plan s.unloaded .inputs s.inputs
  frames : Placed s.plan s.unloaded .frames s.frames
  notes : Placed s.plan s.unloaded .notes s.notes
  elf : s.elf.size = 64
  phdr : s.phdr.size = s.plan.image.table.2
  symbols : 0 < s.tail.symbols.size
  strings : 0 < s.tail.strings.size

structure Result (initial : ByteArray) (es : List Event) : Prop where
  bounds : DriverExtent.Bounds s.plan.image s.plan.rooms (s.tail.extra s.unloaded) s.plan.size
  fits : Bounded s.plan.size s.queue
  events : ∀ x ∈ DriverJobJoin.stores es, x.1 < s.plan.size
  replay : Replay s.plan.size s.serial initial (visible initial es)
  scheduled : DriverThreads.chunks (DriverWriterReplays.dispatch es) s.plan.size s.queue =
    visible initial es
  size : (visible initial es).size = s.plan.size
  symbols : ∃ v, (s.plan.base,v) ∈ DriverJobJoin.stores es
  strings : ∃ v, (s.plan.base + s.tail.symbols.size,v) ∈ DriverJobJoin.stores es
  slices : ∀ q ∈ s.tail.pieces s.plan.base,
    (visible initial es).extract q.1 (q.1 + q.2.size) = q.2

/-- Commute only the last two serial stages. This lets Tail.written
operate on the buffer that already contains both front headers. -/
theorem survives {capacity touches initial es} (h : s.Checked)
    (map : mapped capacity s.plan.size touches = some initial)
    (join : joined (DriverJobJoin.jobs s.queue) es = true) : s.Result initial es := by
  have f : s.plan.Facts (groups s.content [] (stores s.frames) s.tables s.headers) :=
    facts (t := s.tail) (dynamic := []) h.layout h.files h.split h.extent h.inputs
      (by intro q m; contradiction) h.frames h.notes h.elf h.phdr
  have run := DriverWriterReplays.execute map join
  have replay := DriverWriterReplays.stages map join f
  have fits : Bounded s.plan.size s.queue := by
    intro w m x mx
    simp only [queue,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · exact (List.mem_append.mp mx).elim (f.fits .inputs x) (f.fits .notes x)
    · contradiction
    · exact f.fits .frames x mx
    · exact f.fits .tables x mx
    · exact f.fits .headers x mx
  have logged {i} (mem : ∃ v, (i,v) ∈ s.tables) :
      ∃ v, (i,v) ∈ DriverJobJoin.stores es := by
    obtain ⟨v,m⟩ := mem
    have localMem : some (i,v) ∈ DriverJobJoin.history 3 es := by
      rw [DriverJobJoin.history_eq join]
      change some (i,v) ∈ s.tables.map some ++ [none]
      exact List.mem_append_left _ (List.mem_map_of_mem m)
    obtain ⟨⟨j,a⟩,e,eq⟩ := List.mem_filterMap.mp localMem
    change (if 3 = j then some a else none) = some (some (i,v)) at eq
    split at eq
    · exact ⟨v,List.mem_filterMap.mpr ⟨(j,a),e,Option.some.inj eq⟩⟩
    · contradiction
  obtain ⟨sym,str⟩ := s.tail.nonempty (base := s.plan.base) h.symbols h.strings
  have len : initial.size = s.plan.size := by rw [run.fresh]; exact Array.size_replicate
  refine ⟨DriverExtent.bounds h.layout h.extent,fits,?_,replay,run.scheduled,?_,
    logged sym,logged str,?_⟩
  · intro x m
    obtain ⟨w,mw,mx⟩ := mixed_mem run.mixed x m
    exact fits w mw x mx
  · rw [DriverJobJoin.visible_eq,DriverExtent.write_size,len]
  · have free : Apart s.serial := f.apart
    simp only [serial,Apart,List.pairwise_cons] at free
    have last := free.2.2.2.2.1 s.headers List.mem_cons_self
    let b := write ([s.content.inputs,[],stores s.frames,s.content.notes].foldl write initial) s.headers
    have size : b.size = s.plan.size := by
      simp only [b,List.foldl_cons,List.foldl_nil,DriverExtent.write_size,len]
    have exactTail := s.tail.written (b := b) h.layout (h.extent.trans (congrArg some size.symm))
    rw [replay.written]
    change ∀ q ∈ s.tail.pieces s.plan.base,
      (write (write ([s.content.inputs,[],stores s.frames,s.content.notes].foldl write initial)
        s.tables) s.headers).extract q.1 (q.1 + q.2.size) = q.2
    rw [← write_comm last]
    unfold tables
    rw [h.split]
    exact exactTail.2.1

open LinkReference.Equivalence

/-- The pipeline writes the very buffer whose slices were proved above
when its calls return these pieces at the same placement. -/
theorem Result.pipeline {s : Static} {i : Between} {c : Calls i.types} {p : Program i.types}
    {o : i.Sections} {a : i.Addresses} {initial es} (r : s.Result initial es) (slots : i.Slots)
    (extent : Stage.extent c p o a = some s.plan.size)
    (inputs : c.contents p.settings p.files p.binding o a = some s.content)
    (dynamic : c.dynamic p.settings p.files p.binding o a = some [])
    (frames : c.unwind p.settings p.files p.binding o a = some (stores s.frames))
    (tail : c.tables p.settings p.files p.binding o a = some s.tables)
    (front : c.headers p.settings p.files p.binding o a = some s.headers) :
    (driven c).write p slots (o,a) = some (visible initial es) := by
  rw [r.replay.written,r.replay.fresh]
  simp [driven,Stage.apply,Stage.rewrite,Stage.headers,extent,inputs,dynamic,frames,tail,front,serial]

#print axioms survives
#print axioms Result.pipeline
end Static
end DriverReplayTail
