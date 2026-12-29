import DriverImageTrace
import DriverImageOpenPc
import DriverImageHeaders
import DriverImagePages
import DriverWriterApartStripped

/-! Read the stripped caller's completed schedule. One post-borrow vector
feeds the header encoder, the native LOAD projection and the open file.
The production projection still owes the callback installation, assignment
geometry and the placement of the three active jobs. -/
namespace LinkReference.Equivalence.DriverPairTrace
open DriverHeaderReturn DriverHeaderTransport DriverImageTrace
open DriverPositiveExample SystemLink.Meaning
open DriverImageOpen.Pc (Assigned loadOf)

variable {ss : List Segment} {b : ByteArray} {a : DriverImageOpen.Placement}

/-- Permissions and geometry before emission, in native LOAD order. -/
structure Geometry (a : DriverImageOpen.Placement) : Prop where
  flags : a.loads.map (·.flags) = [4,5,6]
  front : ∃ p ∈ a.loads, p.segment.offset = 0 ∧ 288 ≤ p.segment.filesz
  page : ∀ p ∈ a.loads, p.segment.offset % 4096 = p.segment.vaddr % 4096
  alone : a.loads.Pairwise DriverImagePages.Before

theorem three (g : Geometry a) (same : a.loads = ss.map loadOf) : ss.length = 3 := by
  simpa [same] using congrArg List.length g.flags

/-- No extra permission, stack or serialized-table witness. -/
theorem placement (g : Geometry a) (same : a.loads = ss.map loadOf) (h : Returned b ss) :
    DriverImageHeaders.Placement (a.loads.map DriverImageOpen.loadRow) (rows ss) := by
  have count := three g same
  apply DriverImageHeaders.Placement.gnu h.plan.fit
  · rw [same,List.map_map]
    change (rows ss).filter (·.kind == 1) = ss.map placed
    simp [rows,List.filter_map,Function.comp_def,placed,stack]
    rw [List.filter_eq_self.mpr (by intros; rfl)]
  · rw [List.map_map]
    exact g.flags
  · simp [rows,count]
  · obtain ⟨p,m,off,room⟩ := g.front
    exact ⟨_,List.mem_map_of_mem m,off,room⟩
  · exact ⟨stack,by simp [rows],rfl,rfl⟩

variable {A S I Z M ε : Type} {src : DriverTypedHeader.Source S I Z M}
  {arch : A} {call : Option (Nat × List Z)} {last : List Z}
  {x : DriverTypedHeader.Fields A S I Z M} {seg : Z → Segment}
  {err : ε} {more : Extra} {old : ByteArray}

/-- Recover the other Pc guards from the return on the reached table.
The native permissions supply the one count that success alone cannot fix. -/
theorem policy (g : Geometry a) (same : a.loads = (last.map seg).map loadOf)
    (pages : call = some (4096,last)) (joined : Joined src arch call x)
    (ok : run err more seg x old = .ok b) : Pc src last seg more := by
  have len := three g same
  rw [(joined_iff _ _ pages _).mp joined] at ok
  unfold run at ok
  dsimp only [DriverTypedHeader.result] at ok
  have passed {p : Prop} [Decidable p] {v : Except ε ByteArray}
      (eq : (if p then v else .error err) = .ok b) : p := by
    split at eq
    · assumption
    · contradiction
  obtain ⟨_,count,_,spare,_,nx,phdr,relro,backed,lo,hi,offset⟩ := passed ok
  exact ⟨by rw [count,len],by simpa using len,backed,spare,nx,phdr,relro,⟨lo,hi⟩,offset⟩

structure Read (a : DriverImageOpen.Placement) (b : ByteArray) (ss : List Segment) : Prop where
  trace : Returned b ss
  opened : DriverImageOpen.Readback a b
  table : DriverImageHeaders.Placement (a.loads.map DriverImageOpen.loadRow) (rows ss)
  four : Relr.Elf.number b 56 2 = 4
  geometry : Geometry a
  sites : DriverImageOpen.Sited a

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem Read.layout (h : Read a b ss) (extra : List Section)
    (w : SystemLink.Meaning.Places) {point : Nat} (empty : w.startup = some (point,point))
    {f : File} (ok : File.open b w.startup = .ok f) :
    let c : Case := ⟨PC.program.grown extra,w,f⟩
    c.headers = true ∧ c.pages = true := by
  rw [empty] at ok
  refine ⟨DriverImageHeaders.headers h.table h.trace.bytes h.trace.kind ?_ ok,
    DriverImagePages.pages h.opened.headers h.four h.opened.loaded h.geometry.flags
      h.geometry.page h.sites.low h.geometry.alone ok _ _⟩
  change PC.program.options.execStack = false
  kernel_rfl

structure Remaining (c : Case) : Prop where
  listed : c.listed = true
  apart : c.apart = true
  required : c.required = true
  enters : c.enters = true
  ranges : c.ranges = true
  walked : c.walked = true
  stepped : c.stepped = true
  contents : DriverOwesJoin.Contents c
  starts : c.startsAndStops = true

def Read.image (h : Read a b ss) (extra : List Section) (w : SystemLink.Meaning.Places)
    (point : Nat) (allowed : PC.program.allows extra = true)
    (empty : w.startup = some (point,point)) (count : w.count = 0)
    (rest : ∀ f, File.open b w.startup = .ok f → DriverReadPages.Readback f.view (rows ss) →
      Remaining ⟨PC.program.grown extra,w,f⟩) : DriverScopeJoin.Image b := by
  apply h.trace.image extra w point allowed empty h.opened.headers count
  intro f ok seen
  obtain ⟨headers,pages⟩ := h.layout extra w empty ok
  obtain ⟨l,a,r,e,s,v,t,c,k⟩ := rest f ok seen
  exact ⟨⟨l,a,r,e,s,v,headers,t,pages⟩,c,k⟩

#print axioms placement
#print axioms policy
#print axioms Read.layout
#print axioms Read.image
end LinkReference.Equivalence.DriverPairTrace
