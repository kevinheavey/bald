import DriverNoGrowPair
import DriverOpenStaticRead
import DriverProductionObserveCalls
import DriverNoGotAlias
import DriverSlotTransport

/-! The stripped GNU pair needs no GOT words. The scan checks source
relocations. The alias sweep also has to exclude loader fills in the
file opened at the assigned addresses. -/
namespace LinkReference.Equivalence.DriverImageSlots
open SystemLink SystemLink.Meaning SystemLink.Stages DriverPositiveExample
open DriverProductionObserve
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Input obligation of DriverGotFallback.scheduled, before choosing a
layout or running any writer. -/
theorem domain : DriverSlotTransport.Slice PC.program := by
  have objects : (PC.program.link.source.files.toList.all fun f =>
      !Chosen.added f && f.comdats.isEmpty) = true := by kernel_rfl
  simp only [List.all_eq_true,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_iff] at objects
  exact ⟨DriverNoGrowPair.selection.off,DriverNoGrowPair.selection.numbered,
    ⟨by kernel_rfl,by kernel_rfl,fun f hf => objects f (Array.mem_toList_iff.mpr hf),
      DriverNoGrowPair.plain⟩,by kernel_rfl⟩

theorem restored {extra} (allowed : PC.program.allows extra = true) :
    PC.program.grown extra = PC.program := by
  rw [(DriverNoGrowPair.selection.unique {} extra).mp allowed]
  exact (DriverNoGrowPair.unchanged {}).2.1

/-- All placed rows, including those outside any particular writer's
kept mask. No condition on addresses or on the patched displacement. -/
theorem relative {extra} (allowed : PC.program.allows extra = true)
    (w : SystemLink.Meaning.Places) (f : File) :
    DriverNoGotAlias.Relative ⟨PC.program.grown extra,w,f⟩ := by
  rw [restored allowed]
  exact DriverNoGotAlias.ofCovers domain.directRows (fun _ _ => rfl)

variable {T : LinkRoutes.Types} {ε G P R D L : Type} {c : LinkRoutes.Calls T}
  {x : T.Settings} {us : List T.Object} {r : Sites T ε G P R D L}
  {p : DriverProductionObserve.Prepared c x us} {a : R} {d : D} (o : DriverProductionObserve.Output r p a d)
  (place : T.Shape → T.Addresses → SystemLink.Meaning.Places)

/-- Project both fields from the very native value passed to emit. -/
def assigned := place (r.frames o.native) (r.addresses o.native)

theorem same : assigned o place = place o.plan.frames o.plan.addresses := by
  rw [assigned,o.frames,o.addresses]

/-- Discharge Contents.slots for every successful open in Image.fields.
The header and empty-startup obligations are already shared by Image. -/
theorem slots {extra start f} (allowed : PC.program.allows extra = true)
    (empty : (assigned o place).startup = some (start,start))
    (read : File.open o.jobs.image (assigned o place).startup = .ok f) :
    (⟨PC.program.grown extra,assigned o place,f⟩ : Case).slots = true :=
  DriverNoGotAlias.slots read empty (relative allowed _ _)

theorem opened {extra start} (allowed : PC.program.allows extra = true)
    (empty : (assigned o place).startup = some (start,start))
    (headers : DriverOpenStatic.Headers o.jobs.image) :
    r.checked d = .ok o.jobs.image ∧
    ∃ f, File.open o.jobs.image (assigned o place).startup = .ok f ∧
      f.bytes = o.jobs.image ∧
      (⟨PC.program.grown extra,assigned o place,f⟩ : Case).slots = true := by
  obtain ⟨f,read,bytes,_⟩ := headers.opened start
  rw [← empty] at read
  exact ⟨o.result,f,read,bytes,slots o place allowed empty read⟩

/-- The six remaining contents obligations at the exact Image.fields read. -/
theorem contents {extra start f} (allowed : PC.program.allows extra = true)
    (empty : (assigned o place).startup = some (start,start))
    (read : File.open o.jobs.image (assigned o place).startup = .ok f) :
    let k : Case := ⟨PC.program.grown extra,assigned o place,f⟩
    k.sections = true → k.routines = true → k.edges = true →
    k.featured = true → k.resolvers = true → k.guarded = true →
    DriverOwesJoin.Contents k := by
  intro k sections routines edges featured resolvers guarded
  exact ⟨sections,routines,edges,slots o place allowed empty read,featured,resolvers,guarded⟩

#print axioms contents
#print axioms domain
#print axioms restored
#print axioms slots
#print axioms opened
end LinkReference.Equivalence.DriverImageSlots
