import DriverNoGrowth

/-! Section retention for ordinary static selections. The input rows are read
from the object headers, independently of the selected atoms or symbol uses. -/
namespace LinkReference.Equivalence.DriverNoClones
open Std SystemLink SystemLink.Meaning SystemLink.Stages DriverNoGrowth

variable {p : Selection} {c : Chosen}

/-- Number occurrences before pairing a file with its original section indices.
Two objects with the same path can contribute the same section number. -/
def rows (p : Selection) : List (SystemLink.Stages.Unit × Nat) :=
  (List.range p.link.source.files.size).flatMap fun f =>
    (p.link.source.files[f]!.sections.toList.filter fun d => d.alloc && !Frames.named d).map
      fun d => (Chosen.called p f,d.index)

structure Regular (p : Selection) : Prop where
  static : p.options.static = true
  libraries : p.link.source.libraries = #[]
  objects : ∀ file ∈ p.link.source.files, Chosen.added file = false ∧ file.comdats = []
  plain : Frameless p.link.source

/-- Only file and section observations. No hypotheses about roots or definitions. -/
structure Report (p : Selection) (c : Chosen) : Prop where
  files : c.files = (Chosen.units p).toList
  libraries : c.libraries = []
  exports : c.exports = {}
  retained : ∀ row ∈ rows p, row ∈ c.kept

theorem retained (h : Selected p) (r : Regular p) (out : Report p c)
    {s : Section} (mem : s ∈ p.sections) : c.keeps p s = true := by
  obtain ⟨a,ha,rfl⟩ := mem_sections.mp mem
  have cand := (h.source a ha).1
  obtain ⟨hf,hn⟩ := Live.candidate_place cand
  have file : p.link.source.files[a.file]! ∈ p.link.source.files := by
    rw [getElem!_pos p.link.source.files a.file hf]
    exact Array.getElem_mem _
  have real : p.link.source.files[a.file]!.path ≠ "<common>" := by
    intro eq
    have bad := (r.objects _ file).1
    rw [Chosen.added,eq] at bad
    exact (by cbv : ("<common>".startsWith "<" || "<common>" == "--defsym") ≠ false) bad
  simp only [position,Chosen.keeps,Chosen.keepsIn,beq_eq_false_iff_ne.mpr real]
  apply HashSet.mem_iff_contains.mp
  apply out.retained
  refine List.mem_flatMap.mpr ⟨a.file,List.mem_range.mpr hf,?_⟩
  refine List.mem_map.mpr ⟨Live.at' p.link.source a.file a.data.index,?_,?_⟩
  · apply List.mem_filter.mpr
    refine ⟨Array.mem_toList_iff.mpr ?_,Bool.and_eq_true_iff.mpr ⟨?_,by simp [r.plain _ _ cand]⟩⟩
    · unfold Live.at'
      rw [getElem!_pos p.link.source.files[a.file]!.sections a.data.index hn]
      exact Array.getElem_mem _
    · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cand).1).1
  · exact Prod.ext rfl (h.numbered _ _ cand)

private theorem filtered {test : Atom → Bool} {s : Section}
    (mem : s ∈ (p.atoms.filter test).toList.map position) : s ∈ p.sections := by
  obtain ⟨a,ha,pos⟩ := List.mem_map.mp mem
  exact mem_sections.mpr ⟨a,(Array.mem_filter.mp (Array.mem_toList_iff.mp ha)).1,pos⟩

/-- With retention, even a single nonempty clone table makes clones nonempty. -/
theorem clones_iff (all : ∀ s ∈ p.sections, c.keeps p s = true) :
    c.clones p = [] ↔ ∀ a ∈ p.atoms, a.data.name = ".tm_clone_table" → a.data.size = 0 := by
  unfold Chosen.clones
  dsimp only
  constructor
  · intro empty a ha name
    apply Classical.byContradiction
    intro size
    have row : position a ∈ (p.atoms.filter fun b =>
        b.data.name == ".tm_clone_table" && b.data.size != 0).toList.map position :=
      List.mem_map.mpr ⟨a,Array.mem_toList_iff.mpr (Array.mem_filter.mpr ⟨ha,by simp [name,size]⟩),rfl⟩
    split at empty
    · exact (List.ne_nil_of_mem row) empty
    · rename_i no
      exact no (List.any_eq_true.mpr ⟨_,row,all _ (filtered row)⟩)
  · intro none
    split
    · apply List.eq_nil_iff_forall_not_mem.mpr
      intro s mem
      obtain ⟨a,ha,_⟩ := List.mem_map.mp mem
      obtain ⟨ha,test⟩ := Array.mem_filter.mp (Array.mem_toList_iff.mp ha)
      simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at test
      exact test.2 (none a ha test.1)
    · rfl

theorem lost (all : ∀ s ∈ p.sections, c.keeps p s = true) : c.lost p = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro s mem
  change ¬ (!c.keeps p s) = true
  suffices s ∈ p.sections from by simp [all _ this]
  simp only [List.mem_append,List.mem_flatMap] at mem
  rcases mem with (imp | clone) | ⟨k,_,target | bound⟩
  · exact filtered imp
  · unfold Chosen.clones at clone
    dsimp only at clone
    split at clone
    · exact filtered clone
    · contradiction
  · unfold Chosen.target at target
    split at target <;> try contradiction
    split at target
    · rename_i known
      cases List.mem_singleton.mp target
      exact HashSet.mem_iff_contains.mpr known
    · contradiction
  · unfold Chosen.between at bound
    split at bound <;> try contradiction
    split at bound
    · exact filtered bound
    · contradiction

/-- Exclude the name at the input, before any adaptation of sizes. -/
def NoTables (p : Selection) : Prop :=
  ∀ f n, Live.Ordinary p.link.source f n → (Live.at' p.link.source f n).name ≠ ".tm_clone_table"

theorem empty (h : Selected p) (r : Regular p) (out : Report p c) (none : NoTables p) :
    c.clones p = [] ∧ c.lost p = [] := by
  have all := fun s hs => retained h r out (s := s) hs
  refine ⟨(clones_iff all).mpr ?_,lost all⟩
  intro a ha name
  obtain ⟨cand,same⟩ := h.source a ha
  exact False.elim (none _ _ ⟨Live.candidate_place cand,cand,r.plain _ _ cand⟩ (same.trans name))

private theorem sameFiles (r : Regular p) (out : Report p c) : c.sameFiles p = true := by
  have all : p.link.source.files.filter (!Chosen.added ·) = p.link.source.files := by
    apply Array.toList_inj.mp
    rw [Array.toList_filter]
    exact List.filter_eq_self.mpr fun f hf => by simp [(r.objects f (Array.mem_toList_iff.mp hf)).1]
  simp [Chosen.sameFiles,all,out.files,Chosen.units,HashSet.contains_ofList]

/-- For static output, the sole remaining condition is the home of each
used global. This includes references from the retained sections. -/
theorem fits_iff (h : Selected p) (r : Regular p) (out : Report p c) :
    c.Fits p ↔ ∀ k ∈ c.used p, c.homes[p.link.name k]? = some (Chosen.home p k) := by
  refine ⟨fun fits _ used => fits.home used,fun homes => ?_⟩
  have defs : c.moved p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k hk
    change ¬ (c.homes[p.link.name k]? != some (Chosen.home p k)) = true
    simp [homes k hk]
  have libs : c.sameLibraries p = true := by
    simp [Chosen.sameLibraries,out.libraries,Resolved.loads,r.libraries]
  have vis : c.shown p = [] := by simp [Chosen.shown,exportable,exportedFor,r.static]
  have exp : c.misexported p = [] := by
    unfold Chosen.misexported
    rw [out.exports]
    simp [exported,exportable,exportedFor,r.static]
  have kept := lost (p := p) (c := c) fun _ mem => retained h r out mem
  simp [Chosen.Fits,Chosen.conditions,sameFiles r out,libs,defs,vis,exp,kept]

/-- The conclusion of Claim.sound at a successful choice. The report can
come from any selector satisfying the stated row and name observations. -/
theorem sound {o : Options} {inputs : List Input} {named : List Nat}
    (ok : Chosen.choose o inputs named = .ok p) (off : o.gc = false)
    (nums : Numbered p.link.source) (r : Regular p) (out : Report p c)
    (homes : ∀ k ∈ c.used p, c.homes[p.link.name k]? = some (Chosen.home p k)) :
    ∃ extra, p.allows extra = true ∧ c.Fits (p.grown extra) ∧ c.Within (p.grown extra) := by
  have h := selected ok off nums
  refine ⟨c.extra p,h.allowed c,?_,h.within c⟩
  rw [h.unchanged c r.plain]
  exact (fits_iff h r out).mpr homes

end LinkReference.Equivalence.DriverNoClones
