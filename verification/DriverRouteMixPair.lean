import DriverRouteMix
import DriverWriteJoinPair
import DriverApartFaithReplay

/-! Two concrete sets of jobs for the same static PC32 relocation.
The stripped variant has a NOP fill and the reference directory. The
other has its own symbol and string tables. Compare fields across
variants, and whole files only within a variant. These are Lean models
of the workers, with fixed metadata, not executions of Bald's Rust. -/
namespace LinkReference.Equivalence.DriverRouteMix
open LinkRoutes
open DriverFreshExits (argv Pool)
open DriverPositiveExample.PC (files program own first image)
open DriverWriteJoin (file output lateCopy)
open DriverJobJoin (joined jobs visible)
open DriverSignedDisp (pc)
open DriverSignedDisp.Controls (row)
open Relr.Elf (number)
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def ofStatic (s : DriverReplayTail.Static) : Jobs :=
  ⟨s.plan.size,s.content,DriverWriters.stores s.frames,s.tables,s.headers⟩

theorem staticFree {s : DriverReplayTail.Static} (h : s.Checked) : (ofStatic s).Separated :=
  (DriverWriters.Separation.facts (t := s.tail) (dynamic := []) h.layout h.files
    h.split h.extent h.inputs (by intro q m; contradiction) h.frames h.notes h.elf h.phdr).apart

def symtab := ofStatic file

def stripped : Jobs :=
  ⟨DriverPositiveExample.PC.file.size,DriverApartFaith.content .empty,[],
    DriverApartFaith.directory .empty,DriverApartFaith.front⟩

theorem symtabFree : symtab.Separated := staticFree DriverWriteJoin.checked

theorem strippedFree : stripped.Separated := (DriverApartFaith.facts .empty).apart

/-- The entire copy-and-patch suffix agrees, including order. In both
queues the patch is the signed insertion for the actual atom and row,
independently of the buffer passed to the insertion. -/
theorem common (b : ByteArray) :
    let f := image.fieldOf 0 (row (-4)) pc
    image.plan.atoms[0]!.data.relocs[0]? = some (row (-4)) ∧
    file.inputs = ([0,3,1,4].map fun i =>
      (image.layout.offsets[i]!,image.plan.atoms[i]!.data.data)) ++
      [(image.layout.offsets[0]! + f.reloc.offset,DriverSignedDisp.payload image.machine f.rule b 4099 f.value)] ∧
    stripped.content.inputs =
      DriverWriters.stores [(4096,⟨Array.replicate 9 144⟩)] ++ symtab.content.inputs := by
  refine ⟨DriverSignedDisp.Controls.live.1,DriverWriteJoin.inputs b,?_⟩
  change DriverWriters.stores DriverApartFaith.copies ++ [] = _ ++ DriverWriters.stores file.inputs
  rw [DriverApartFaith.copies_eq,List.append_nil]
  rfl

theorem symtabResult (k : Nat) : symtab.result = output k :=
  (serial symtabFree (DriverWriteJoin.run k).1).symm

theorem strippedResult : stripped.result = own := by
  have empty (b : ByteArray) : write b [] = b := rfl
  simp only [Jobs.result,Jobs.queue,stripped,List.foldl_cons,List.foldl_nil,empty,
    show (DriverApartFaith.content .empty).notes = [] from rfl,List.append_nil]
  exact DriverApartFaith.written

variable {disk : DriverFreshExits.State} {mix : Nat → List Stores → ByteArray}

/-- Join events include returns. Every accepted log yields the very
buffer that the route returns, including for a scheduler that implements
that log via chunks. -/
theorem joinedRoute (missing : disk.cache.bind files.read = none) (pool : Pool)
    {es} (ok : joined (jobs file.queue) es = true) :
    let b := visible (zeros 8712) es
    linker symtab (DriverThreads.chunks (DriverWriterReplays.dispatch es)) disk pool files argv =
      some b ∧ b = output 11 ∧ number b 4099 4 = 1 := by
  have eq : visible (zeros 8712) es = symtab.result := by
    rw [DriverJobJoin.visible_eq]
    exact threads (DriverJobJoin.mixed ok) (together symtabFree) _
  have same := eq.trans (symtabResult 11)
  have run := (execution missing pool symtabFree
    (DriverThreads.chunk_threads (DriverWriterReplays.dispatch es))).2.1
  refine ⟨run.trans (congrArg some eq.symm),same,?_⟩
  exact (congrArg (fun b => number b 4099 4) same).trans (DriverWriteJoin.observed 11).2

/-- The only invocation covered here is the guarded GNU command.
Separation and successful replay have both been discharged. -/
theorem pair (missing : disk.cache.bind files.read = none) (pool : Pool) (legal : Threads mix) :
    linker symtab mix disk pool files argv = some (output 11) ∧
    Stage.link (calls symtab) files argv = some (output 11) ∧
    linker stripped mix disk pool files argv = some own ∧
    Stage.link (calls stripped) files argv = some own ∧
    referenceFor DriverFreshExits.driver files argv = some own ∧
    Shows program own ∧ ¬ Excused program ∧
    number first 67 4 = 0 ∧ number own 4099 4 = 1 ∧
    number (output 11) 4099 4 = 1 ∧
    (output 11).extract 4099 4103 = own.extract 4099 4103 ∧
    number (output 11) 24 8 = number own 24 8 := by
  obtain ⟨_,a,c,_⟩ := execution missing pool symtabFree legal
  obtain ⟨_,b,d,_⟩ := execution missing pool strippedFree legal
  rw [symtabResult 11] at a c
  rw [strippedResult] at b d
  obtain ⟨asked,inside,ref,_,_,word,_⟩ := DriverApartFaith.replay
  obtain ⟨_,_,zero,entry,field,slice⟩ := DriverWriteJoin.agreement
  exact ⟨a,c,b,d,ref,reference_shows asked ref,inside,zero,word,field.trans word,slice,entry⟩

/-- Quantify independently over the actual histories. Read back from
their writes, without assuming that either matches a given output. -/
theorem readback (missing : disk.cache.bind files.read = none) (pool : Pool)
    {xs ys} (hx : Mixed file.queue xs) (hy : Mixed stripped.queue ys) :
    let a := write (zeros 8712) xs
    let b := write (zeros stripped.size) ys
    let f := image.fieldOf 0 (row (-4)) pc
    linker symtab (dispatch symtab xs) disk pool files argv = some a ∧
    linker stripped (dispatch stripped ys) disk pool files argv = some b ∧
    a = output 11 ∧ b = own ∧
    a.extract 4099 4103 = b.extract 4099 4103 ∧
    number a 4099 4 = 1 ∧ number b 4099 4 = 1 ∧
    (number a 4099 4 : Int) = f.value ∧
    (number b 4099 4 : Int) = 0x401008 + (row (-4)).addend - f.addr := by
  obtain ⟨left,x⟩ := history missing pool symtabFree hx
  obtain ⟨right,y⟩ := history missing pool strippedFree hy
  have a : write (zeros 8712) xs = output 11 := x.trans (symtabResult 11)
  have b := y.trans strippedResult
  dsimp only
  refine ⟨left,right,a,b,?_⟩
  rw [a,b]
  obtain ⟨_,_,_,_,_,slice⟩ := DriverWriteJoin.agreement
  obtain ⟨_,_,addr,val,_⟩ := DriverSignedDisp.Controls.live
  have one := (DriverWriteJoin.observed 11).2
  have other := DriverApartFaith.replay.2.2.2.2.2.1
  refine ⟨slice,one,other,?_,?_⟩
  · rw [one,val]; rfl
  · rw [other,addr]; decide

/-- Concrete cold run. The first trace pauses between copies and patch.
The stripped queue also admits a legal history. -/
theorem cold (pool : Pool) :
    let d := DriverFreshExits.Cases.cold
    ∃ xs ys, Mixed file.queue xs ∧ Mixed stripped.queue ys ∧
      linker symtab (dispatch symtab xs) d pool files argv = some (output 11) ∧
      linker stripped (dispatch stripped ys) d pool files argv = some own := by
  obtain ⟨ys,hy,_⟩ := DriverWitness.together.2.2.1 stripped.size stripped.queue
  have hx := DriverWriteJoin.splitTrace.1
  obtain ⟨l,r,a,b,_⟩ := readback (disk := DriverFreshExits.Cases.cold) (by kernel_rfl) pool hx hy
  exact ⟨_,ys,hx,hy,l.trans (congrArg some a),r.trans (congrArg some b)⟩

/-- Separation cannot repair a reordered input job. Every scheduler for
the altered queue returns a zero field, and that job's split trace fails
the original FIFO check. -/
theorem late (missing : disk.cache.bind files.read = none) (pool : Pool) (legal : Threads mix) :
    (linker (ofStatic lateCopy) mix disk pool files argv).map (fun b => number b 4099 4) =
      some 0 ∧ joined (jobs file.queue) (DriverJobPair.events lateCopy 11) = false := by
  obtain ⟨ok,zero,bad⟩ := DriverWriteJoin.lost
  have eq := serial (staticFree ok) (DriverThreads.chunk_threads
    (DriverWriterReplays.dispatch (DriverJobPair.events lateCopy 11)))
  rw [(execution missing pool (staticFree ok) legal).2.1,← eq,Option.map_some]
  exact ⟨congrArg some zero,bad⟩

#print axioms common
#print axioms joinedRoute
#print axioms pair
#print axioms readback
#print axioms cold
#print axioms late
end
end LinkReference.Equivalence.DriverRouteMix
