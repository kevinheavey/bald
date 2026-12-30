import DriverRegularKeepCalls
import DriverRegularKeepGroups
import DriverRegularKeepOrder
import DriverRegularKeepReference
import DriverRegularKeepReport
import DriverNoGrowPair
import DriverNoLibChoice

/-! Connect a parsed direct-object run to the reference selection.
A count check excludes additional linker-generated objects.
No information about marks, selected atoms or COMDAT outcomes is an input. -/
namespace LinkReference.Equivalence.DriverRegularKeep
open CoreLink LinkRoutes SystemLink SystemLink.Meaning SystemLink.Stages
open DriverGnuDomain DriverNoGrowth
open DriverNoGrowPair (allocated mem_allocated exact_sections)

def mask (x : Run) (s : Section) : Bool :=
  x.live s.1 s.2 && (allocated x.files.toArray).contains s

def observed (x : Run) (base : Chosen) : Chosen :=
  report x.files.toArray x.live base

private theorem objectsOnly (fs : List ObjectFile) : Resolved.shareds (fs.map Input.object) = [] := by
  induction fs <;> simp_all [Resolved.shareds]

/-- The first equality is for input slots, including metadata. The second
compares the allocation-filtered mask at every pair of natural numbers.
Chosen.keeps uses a default unit for an invalid file, so bound that lookup. -/
structure Exact (x : Run) (p : Selection) : Prop where
  files : p.link.source.files = x.files.toArray
  raw : ∀ f n, x.live f n = true ↔ Live.Place p.link.source f n
  agreesOnInputs : ∀ f n, Live.Place p.link.source f n →
    x.live f n = !p.link.source.dropped[f]!.contains n
  sections : ∀ s, mask x s = true ↔ s ∈ p.sections
  rows : ∀ base f n, ∀ _ : f < p.link.source.files.size,
    (observed x base).keeps p (f,n) = true ↔ (f,n) ∈ p.sections
  selected : Selected p
  plain : Frameless p.link.source

variable {x : Run} {p : Selection} {o : Options} {fs : Files}
  {paths : List String} {strip : Bool} {named : List Nat}

/-- No archive members, linker-created objects or changes to the direct
objects between parsing and selection. The GNU header checks supply the
indices, absence of groups, and exclusions for special sections. -/
theorem selection (domain : Domain fs (argv strip paths))
    (run : (driven (calls o strip)).select fs (argv strip paths) = some x)
    (choice : Chosen.choose o (x.files.map Input.object) named = .ok p)
    (count : p.link.source.files.size = paths.length)
    (machine : o.machine = .x86) (gnu : o.lazy = false)
    (script : o.script = none) (defs : o.definitions = []) (off : o.gc = false) :
    Exact x p := by
  obtain ⟨_,parsed,_,live⟩ := LinkRoutes.known run
  obtain ⟨names,all⟩ := reads domain parsed
  have files : p.link.source.files = x.files.toArray :=
    directFiles choice machine gnu script defs (by erw [count,← names,List.length_map])
  have groups : ∀ u ∈ x.files, u.comdats = [] := by
    intro u mem
    obtain ⟨_,_,small,read⟩ := all u mem
    exact noGroups small read
  have source : ∀ u ∈ p.link.source.files, Read fs u := by
    rw [files]
    exact fun u mem => all u (List.mem_toArray.mp mem)
  have direct : ∀ u ∈ p.link.source.files, u.path ≠ "<common>" :=
    fun u mem => (source u mem).1
  have no : ∀ u ∈ p.link.source.files, u.comdats = [] := by
    rw [files]
    exact fun u mem => groups u (List.mem_toArray.mp mem)
  have header (f n : Nat) (slot : Live.Place p.link.source f n) :
      (Live.at' p.link.source f n).index = n ∧
      Live.consumed (Live.at' p.link.source f n) = false ∧
      ((Live.at' p.link.source f n).alloc = true →
        Frames.named (Live.at' p.link.source f n) = false) := by
    obtain ⟨_,_,small,read⟩ := source p.link.source.files[f]! (by
      rw [getElem!_pos p.link.source.files f slot.1]
      exact Array.getElem_mem _)
    exact headers small read n slot.2
  have sel := selected choice off fun f n cand => (header f n (Live.candidate_place cand)).1
  have plain : Frameless p.link.source := by
    intro f n cand
    exact (header f n (Live.candidate_place cand)).2.2
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cand).1).1
  have loss := undropped choice machine gnu script defs (DriverNoLibChoice.selected machine gnu (objectsOnly x.files) choice) no
  have survives := exact_sections sel plain (fun f n slot => (header f n slot).2.1) loss
  have raw : ∀ f n, x.live f n = true ↔ Live.Place p.link.source f n := by
    rw [(route parsed off).2] at live
    split at live
    · rw [← Option.some.inj live]
      exact kept_iff (o := o) (strip := strip) files groups
    · contradiction
  refine ⟨files,raw,?_,?_,?_,sel,plain⟩
  · intro f n slot
    rw [(raw f n).mpr slot,loss f n slot]
    rfl
  · rintro ⟨f,n⟩
    simp only [mask,← files,Bool.and_eq_true,List.contains_iff_mem,raw,survives,mem_allocated]
    exact ⟨And.right,fun h => ⟨h.1,h⟩⟩
  · intro base f n hf
    rw [observed,← files,keeps direct _ _ _ _ hf,survives,mem_allocated]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,(header f n h.1).2.1,(raw f n).mpr h.1⟩⟩

/-- Even for a unit that does not occur in the inputs, the report has
exactly the image of the selected positions under occurrence numbering. -/
theorem Exact.members (h : Exact x p) (base : Chosen) (u : SystemLink.Stages.Unit) (n : Nat) :
    (u,n) ∈ (observed x base).kept ↔ ∃ f, (f,n) ∈ p.sections ∧ Chosen.called p f = u := by
  rw [observed,← h.files,mem_report]
  constructor
  · rintro ⟨f,slot,name,alloc,ordinary,mark⟩
    have cand : Live.candidate p.link.source f n = true := by
      unfold Live.candidate
      have loss := h.agreesOnInputs f n slot
      rw [mark] at loss
      simp only [Live.at'] at alloc ordinary
      simp only [alloc,ordinary,← loss]
      rfl
    exact ⟨f,h.selected.ordinary f n ⟨slot,cand,h.plain f n cand⟩,name⟩
  · rintro ⟨f,mem,name⟩
    have mark := (Bool.and_eq_true_iff.mp ((h.sections _).mpr mem)).1
    obtain ⟨a,ha,pos⟩ := mem_sections.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pos
    have cand := (h.selected.source a ha).1
    have test := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cand).1
    exact ⟨_,Live.candidate_place cand,name,test.1,by simpa only [Bool.not_eq_true'] using test.2,mark⟩

/-- This discharges the kept-sections condition, including roots, edges,
clones and section ranges, independently of the report's other fields. -/
theorem Exact.retention (h : Exact x p) (base : Chosen) :
    (observed x base).lost p = [] ∧ (observed x base).Within p ∧
    (observed x base).extra p = [] ∧ p.grown [] = p := by
  have empty := h.selected.extra (observed x base)
  have same := h.selected.unchanged (observed x base) h.plain
  have within := h.selected.within (observed x base)
  rw [same] at within
  rw [empty] at same
  refine ⟨DriverNoClones.lost ?_,within,empty,same⟩
  rintro ⟨f,n⟩ mem
  have slot := (h.raw f n).mp (Bool.and_eq_true_iff.mp ((h.sections _).mpr mem)).1
  exact (h.rows base f n slot.1).mpr mem

theorem Exact.agrees (h : Exact x p) (base : Chosen) (f n : Nat)
    (candidate : Live.candidate p.link.source f n = true) :
    mask x (f,n) = (observed x base).keeps p (f,n) := by
  apply Bool.eq_iff_iff.mpr
  rw [h.sections,h.rows base f n (Live.candidate_place candidate).1]

#print axioms selection
#print axioms Exact.members
#print axioms Exact.retention
#print axioms Exact.agrees
end LinkReference.Equivalence.DriverRegularKeep
