import DriverBindingOffersHome
import BindNames

/-! GNU ordinary links. The caller supplies the stage 81 contracts for
resolve_phase1, resolve_mid and resolve_finish, before the reference adds
its own names. The System selection need not use Bald's winner indices. -/
namespace DriverBindingOffers
open BaldStage BindFinish LinkObjects
open SystemLink SystemLink.Meaning SystemLink.Stages
open Relr.Elf.Objects

variable {σ ρ α : Type} [bald_resolve_assign.Foreign σ] [bald_resolve_walk.Foreign ρ]
  [bald_output_apply_types.Foreign α]
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
  {inputs : bald_resolve_walk.Inputs (σ := ρ)} {on : Nat → bald_resolve_walk.Contents}
  {infos after : Nat → FileInfo} {route : List Nat → Nat} {must : List Nat → Prop}
  {d : Demand} {raw : List ByteArray} {us : List (Parsed α)} {m : Match} {lost : List Nat}
  {b : Binding α} {i : LinkResolve.Input} {ps : List LinkObjects.Part}

/-- Provenance of the finished table on the direct path. The GNU image
bounds can be interned without any input symbol. For input globals only
the raw ELF spelling must be nonempty. -/
def Sources (d : Demand) (raw : List ByteArray) (us : List (Parsed α)) (m : Match) (b : Binding α) : Prop :=
  ∀ g ∈ b.globals,
    (∃ f j z, SameUse d raw m f j z ∧ z.binding ≠ 0 ∧ z.name ≠ [] ∧ b.of us f j = some g) ∨
    ∃ n, bald_resolve_assign.Three n ∧ Spells g n

theorem Sources.full (src : Sources d raw us m b) (sp : Spelt raw us m d b) :
    ∀ g ∈ b.globals, ¬ Spells g [] := by
  intro g mg empty
  have nonempty {n} (named : Spells g n) : n = [] := by
    obtain ⟨x,nx,eq⟩ := named
    obtain ⟨y,ny,zero⟩ := empty
    obtain rfl : x = y := by simpa using nx.symm.trans ny
    exact eq.symm.trans zero
  rcases src g mg with ⟨f,j,z,use,glob,ne,atG⟩ | ⟨n,three,named⟩
  · exact ne (nonempty (sp.spelt f j z g use glob atG).2)
  · rw [nonempty named] at three
    exact absurd three (by unfold bald_resolve_assign.Three; decide)

/-- Inputs to the two stage 81 results. No linker-owned name, agreement
of winners, or spelling of a returned regular global is assumed. -/
structure Gnu (d : Demand) (raw : List ByteArray) (us : List (Parsed α)) (m : Match)
    (b : Binding α) (i : LinkResolve.Input) (ps : List LinkObjects.Part) (must : List Nat → Prop) : Prop where
  direct : Direct d raw us m
  ordinary : d.mode = .ordinary
  flavor : d.request.options.flavor = some .gnu
  decoded : Decoded d d.request.options i ps
  noNote : m.note = none
  selected : ∀ n, some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot → n ∈ m.slots
  noAssignments : d.request.options.definitions = []
  noArchive : i.archive = []
  noGroups : LinkResolve.discarded i = []
  noDrops : ∀ f s, b.dropped f s = false
  simple : ∀ o ∈ LinkResolve.select i, o.linkonce.entries = []
  unassigned : LinkReference.Equivalence.Unassigned i
  few : ∀ u ∈ us, u.file.sections.val.length ≤ 2^32
  sources : Sources d raw us m b
  image : ∀ n ∈ bald_resolve_bind_undefined.gnuImage, must n
  /-- The entry and any forced names already have regular definitions. -/
  requested : ∀ x ∈ d.request.options.start :: d.request.options.forced,
    ∃ f j z, Sole i f j z ∧ z.name = x.bytes

theorem chosen_bound (w : Whole spell inputs on infos after route d raw raw us m lost b i ps must)
    (a : Gnu d raw us m b i ps must) {choice : LinkReference.Named.Choice} {job : Job}
    (found : LinkReference.Named.Resolves d.request choice job)
    (bounds : ∀ x ∈ choice.bounds, must x.edge.name.bytes)
    {parts : List LinkObjects.Part} (read : Decoded d (choice.request d.request).options job.source.input parts) :
    Backed b.Own choice ∧ Spelt raw us m d b ∧
    Bound d raw us m b (choice.request d.request).options job.source.input parts := by
  have small : ∀ f n, n < 2^32 → m.place f n < 2^32 := by
    intro f n lt
    rwa [a.direct.place]
  have sp := w.spelt a.few small
  have selected : ∀ n, some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot →
      n ∈ m.slots ∨ m.note = some n := fun n h => .inl (a.selected n h)
  have reading : d.reading = .reference := by rw [LinkReference.Equivalence.Demand.reading,a.ordinary]
  obtain ⟨ms,ys,members,decoded⟩ := a.decoded.read
  have files := w.contents _ ⟨ms,members,rfl⟩
  rw [reading] at members decoded
  have backed := w.owns a.flavor members decoded files selected
    (by intro n _ _ _ _ note; rw [a.noNote] at note; cases note)
    (by
      intro x hx _ absent
      obtain ⟨f,j,z,sole,eq⟩ := a.requested x hx
      rw [← eq,sole.wins] at absent
      cases absent) found a.image bounds
  refine ⟨backed,sp,w.offers a.decoded selected ?_ ?_ (a.sources.full sp) ?_ a.few small
    a.simple ?_ a.unassigned _ _ _ (.chosen a.ordinary found backed) read⟩
  · intro n _ _ _ _ note
    rw [a.noNote] at note
    cases note
  · simp [a.noAssignments]
  · intro f s _ _ _ _
    simp [a.noGroups,a.noDrops]
  · intro o _ mem
    rw [a.noArchive] at mem
    cases mem

/-- The definitions field of System selection from one finished table.
The chosen decode and the System summary are independent reference
computations. Both use the same input rows, with the same file numbering. -/
theorem chosen_definitions (w : Whole spell inputs on infos after route d raw raw us m lost b i ps must)
    (a : Gnu d raw us m b i ps must) {choice : LinkReference.Named.Choice} {job : Job}
    (found : LinkReference.Named.Resolves d.request choice job)
    (bounds : ∀ x ∈ choice.bounds, must x.edge.name.bytes)
    {parts : List LinkObjects.Part} (read : Decoded d (choice.request d.request).options job.source.input parts)
    {labels : Labels} {c : Chosen} {p : Selection} (report : c.homes = homes labels us b)
    (all : ∀ k ∈ c.used p, ∃ f j z, Regular p k raw job.source.input parts f j z ∧ labels f = Chosen.called p f) :
    Backed b.Own choice ∧ (∀ k ∈ c.used p, ¬ b.Own (CoreLink.letters (p.link.name k))) ∧
    c.moved p = [] ∧ (c.conditions p)[2]? = some ("definitions",true) := by
  obtain ⟨backed,sp,bound⟩ := chosen_bound w a found bounds read
  exact ⟨backed,definitions a.direct bound sp report all⟩

#print axioms Sources.full
#print axioms chosen_bound
#print axioms chosen_definitions
end DriverBindingOffers
