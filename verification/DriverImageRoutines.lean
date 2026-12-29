import DriverNoGrowPair
import DriverNoRoutines
import DriverReadPagesParser
import DriverScopeDiskMeaning
import DriverScopeJoinMeaning
import DriverScopeJoinWriter

/-! Startup routines of the stripped GNU pair. Recover names from the
input section headers and the loader branch from the writer's bytes.
Case.routines does not inspect the output section-name directory. -/
namespace LinkReference.Equivalence.DriverImageRoutines
open SystemLink SystemLink.Meaning DriverPositiveExample
open DriverDomainNames (Sources permitted sectionName)
open DriverNoRoutines (routineName inputs)
open DriverNoGrowPair (selection)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A null row can point at any string, but cannot be a candidate. -/
theorem candidate {r : Resolved} (src : Sources r) {i j : Nat}
    (live : Live.candidate r i j = true) :
    routineName (Live.at' r i j).name = false := by
  have place := Live.candidate_place live
  simp only [Live.candidate, Bool.and_eq_true, Bool.not_eq_true'] at live
  have alloc : (Live.at' r i j).alloc = true := live.1.1
  obtain ⟨path,b,o,raw,read,same⟩ := src i j place alloc live.2
  have bound := place.2
  unfold Live.at' at alloc ⊢
  rw [same] at bound alloc ⊢
  rcases sectionName raw read j bound with ⟨_,_,dead⟩ | name
  · exact absurd alloc (by simp [dead])
  have clean : permitted.all (fun s => !routineName s) = true := by decide +kernel
  simpa only [Bool.not_eq_true'] using List.all_eq_true.mp clean _ name

/-- Account for ordinary contributions, restored frame rows, and spares
separately. Even an unplaced atom participates in the name check. -/
theorem selected {p : Selection} {extra : List Section} (src : Sources p.link.source)
    (origin : ∀ a ∈ p.atoms, Live.candidate p.link.source a.file a.data.index = true ∧
      (Live.at' p.link.source a.file a.data.index).name = a.data.name)
    (allowed : p.allows extra = true) :
    ∀ a ∈ (p.grown extra).atoms, routineName a.data.name = false := by
  intro a mem
  simp only [Selection.grown, Array.mem_append, Array.mem_map, List.mem_toArray,
    List.mem_map, List.mem_append] at mem
  rcases mem with ⟨x,hx,rfl⟩ | ⟨s,hs,rfl⟩
  · obtain ⟨live,name⟩ := origin x hx
    split
    · exact candidate src live
    · rw [← name]
      exact candidate src live
  · apply candidate src
    rcases hs with frame | spare
    · obtain ⟨f,_,h⟩ := List.mem_flatMap.mp frame
      obtain ⟨n,_,test⟩ := List.mem_filterMap.mp h
      split at test
      · rename_i yes
        cases test
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1).2
      · contradiction
    · obtain ⟨_,_,ok⟩ := Selection.allows_spare allowed spare
      exact ok.loaded

variable {extra : List Section} {b : ByteArray} {w : SystemLink.Meaning.Places} {f : File}

open DriverFreshExits (argv)

theorem pairOn {fs : CoreLink.Files} (ask : AsksSystemFor DriverGnuDomain.inv fs argv PC.program)
    (allowed : PC.program.allows extra = true) :
    inputs (PC.program.grown extra) = true := by
  have src := (DriverDomainNames.selected ask DriverFramesPair.Example.regularPair).1
  apply Array.all_eq_true.mpr
  intro i hi
  have clean := selected src selection.source allowed _ (Array.getElem_mem hi)
  simp only [clean, Bool.not_false, Bool.or_true]

theorem pair (allowed : PC.program.allows extra = true) :
    inputs (PC.program.grown extra) = true :=
  pairOn (fs := PC.files) PC.bfd.1 allowed

/-- The parser obtains the same segments with any startup argument.
Compare with the static read to exclude the dynamic branch even when
the actual endpoints have not yet been identified. -/
theorem direct (headers : DriverOpenStatic.Headers b)
    (read : File.open b w.startup = .ok f) : w.startup.isSome = true := by
  obtain ⟨g,ok,_,_,segments,_⟩ := headers.opened 0
  apply DriverNoRoutines.direct (c := ⟨PC.program,w,f⟩) read
  change f.view.segments.filter (·.kind == 2) = []
  rw [(DriverReadPages.opened read).1,← (DriverReadPages.opened ok).1,segments]
  exact headers.noDynamic

theorem routines (allowed : PC.program.allows extra = true)
    (headers : DriverOpenStatic.Headers b) (read : File.open b w.startup = .ok f) :
    (Case.mk (PC.program.grown extra) w f).routines = true :=
  DriverNoRoutines.routines (pair allowed) (direct headers read)

/-- The six independent obligations left in Image.fields. -/
theorem contents_iff (allowed : PC.program.allows extra = true)
    (headers : DriverOpenStatic.Headers b) (read : File.open b w.startup = .ok f) :
    let c := Case.mk (PC.program.grown extra) w f
    DriverOwesJoin.Contents c ↔ c.sections = true ∧ c.edges = true ∧ c.slots = true ∧
      c.featured = true ∧ c.resolvers = true ∧ c.guarded = true := by
  constructor
  · exact fun h => ⟨h.sections,h.edges,h.slots,h.featured,h.resolvers,h.guarded⟩
  · rintro ⟨s,e,k,t,r,g⟩
    exact ⟨s,routines allowed headers read,e,k,t,r,g⟩

open DriverProductionObserve (Native Output)
open DriverProductionRoot (Front)
open DriverScopeJoin (Execution Caller)
open LinkRoutes (Types Calls)

variable {T : Types} {ε G P R D L : Type} {n : Native T ε G P R D L}
  {u : Caller n} {front : Front T} {t : Calls T} {fs : CoreLink.Files} {a : R} {d : D}

/-- Use the native layout returned after diagnosis, the slots of that
round and the very bytes returned by the caller. The projection into
Places is the pipeline's own interpretation of sections and addresses. -/
theorem written (disk : DriverScopeDisk.Reads fs .caller) (exec : Execution u front t fs)
    (bound : n.bind exec.pop = .ok a) (diag : n.diagnose exec.pop a = .ok d)
    (o : Output n exec.prep a d)
    (m : Meanings (DriverProductionRoot.Program T) T.Slots (T.Sections × T.Addresses))
    (allowed : PC.program.allows extra = true) (headers : DriverOpenStatic.Headers o.jobs.image) :
    let places := m.places o.plan.slots (t.sections (n.frames o.native),n.addresses o.native)
    AsksSystemFor DriverGnuDomain.inv fs argv PC.program ∧
    u.run fs argv = .ok o.jobs.image ∧
    places = m.places o.plan.slots (t.sections o.plan.frames,o.plan.addresses) ∧
    ∀ file, File.open o.jobs.image places.startup = .ok file →
      let c := Case.mk (PC.program.grown extra) places file
      (∀ s, routineName s = true → c.parts (·.name == s) = some []) ∧ c.routines = true := by
  have ask := (DriverScopeDisk.original .caller).asks disk PC.bfd.1
  have clean := pairOn ask allowed
  refine ⟨ask,(exec.image bound diag o).1,?_,?_⟩
  · rw [o.frames,o.addresses]
  · intro file read
    exact ⟨fun _ => DriverNoRoutines.parts_empty clean,
      DriverNoRoutines.routines clean (direct headers read)⟩

#print axioms contents_iff
#print axioms written
end LinkReference.Equivalence.DriverImageRoutines
