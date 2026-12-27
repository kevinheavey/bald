import DriverNoGrowthSelection
import SystemLinkMeaningGrown
import ClaimStages

/-! The extension computed by the selection checker when collection is off.
`grown []` still restores original unwind data and appends missing frame sections.
Thus the general conclusion concerns each existing position, not equality of bytes. -/
namespace LinkReference.Equivalence.DriverNoGrowth
open SystemLink SystemLink.Meaning SystemLink.Stages

variable {p : Selection}

theorem Selected.extra (h : Selected p) (c : Chosen) : c.extra p = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro f _
  apply List.filterMap_eq_nil_iff.mpr
  intro n _
  split
  · rename_i test
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at test
    obtain ⟨⟨⟨cand,plain⟩,absent⟩,_⟩ := test
    have mem := h.ordinary f n ⟨Live.candidate_place cand,cand,plain⟩
    exact absurd (Std.HashSet.mem_iff_contains.mp mem) (by simp [absent])
  · rfl

theorem Selected.allowed (h : Selected p) (c : Chosen) : p.allows (c.extra p) = true := by
  rw [h.extra]
  rfl

theorem Selected.unique (h : Selected p) (c : Chosen) (xs : List Section) :
    p.allows xs = true ↔ xs = c.extra p := by
  rw [h.extra]
  exact ⟨fun ok => Selection.allows_nil ok h.off,fun eq => by rw [eq]; rfl⟩

/-- File numbers and duplicate-path occurrence numbers are unchanged. -/
theorem files (p : Selection) (c : Chosen) :
    (p.grown (c.extra p)).link.source.files = p.link.source.files ∧
    Chosen.units (p.grown (c.extra p)) = Chosen.units p ∧
    c.keeps (p.grown (c.extra p)) = c.keeps p := ⟨rfl,rfl,rfl⟩

/-- Read at the same ordinal, even if the original frame bytes replace a rebuilt section. -/
theorem Selected.at_index (h : Selected p) (c : Chosen) {i : Nat} {a : Atom}
    (at_ : p.atoms[i]? = some a) :
    ∃ b, (p.grown (c.extra p)).atoms[i]? = some b ∧ position b = position a ∧
      b.data.name = a.data.name ∧ (Frames.named a.data = false → b = a) := by
  have bound := (Array.getElem?_eq_some_iff.mp at_).choose
  obtain ⟨cand,name⟩ := h.source a (Array.mem_of_getElem? at_)
  unfold Selection.grown
  dsimp only
  rw [Array.getElem?_append_left (by simpa using bound),Array.getElem?_map,at_,Option.map_some]
  refine ⟨_,rfl,?_⟩
  split
  · rename_i frame
    exact ⟨Prod.ext rfl (h.numbered _ _ cand),name,by simp [frame]⟩
  · exact ⟨rfl,rfl,fun _ => rfl⟩

/-- Every candidate is present after restoration, even if no unwind record survived.
This gives Within independently of Bald's representation of kept sections. -/
theorem Selected.within (h : Selected p) (c : Chosen) : c.Within (p.grown (c.extra p)) := by
  intro f n cand _
  change Live.candidate p.link.source f n = true at cand
  have place := Live.candidate_place cand
  apply mem_sections.mpr
  by_cases known : (f,n) ∈ p.sections
  · obtain ⟨a,mem,pos⟩ := mem_sections.mp known
    obtain ⟨b,hb,rfl | ⟨_,rfl⟩⟩ := Selection.grown_has (c.extra p) mem
    · exact ⟨_,hb,pos⟩
    · exact ⟨_,hb,Eq.trans (b := position a) (Prod.ext rfl (h.numbered _ _ (h.source a mem).1)) pos⟩
  have frame : Frames.named (Live.at' p.link.source f n) = true := by
    apply Classical.byContradiction
    intro no
    exact known (h.ordinary f n ⟨place,cand,by simpa using no⟩)
  refine ⟨⟨f,Live.at' p.link.source f n⟩,?_,Prod.ext rfl (h.numbered _ _ cand)⟩
  apply Array.mem_append_right
  apply List.mem_toArray.mpr
  refine List.mem_map.mpr ⟨(f,n),List.mem_append_left _ ?_,rfl⟩
  refine List.mem_flatMap.mpr ⟨f,List.mem_range.mpr place.1,?_⟩
  refine List.mem_filterMap.mpr ⟨n,List.mem_range.mpr place.2,?_⟩
  have absent : p.sections.contains (f,n) = false := Std.HashSet.contains_eq_false_iff_not_mem.mpr known
  unfold Live.at' at frame
  simp [frame,cand,absent]

def Frameless (r : Resolved) : Prop :=
  ∀ f n, Live.candidate r f n = true → Frames.named (Live.at' r f n) = false

/-- On regular inputs with no candidate unwind table the whole selection is unchanged. -/
theorem Selected.unchanged (h : Selected p) (c : Chosen) (plain : Frameless p.link.source) :
    p.grown (c.extra p) = p := by
  rw [h.extra]
  have no : ∀ a ∈ p.atoms, Frames.named a.data = false := by
    intro a mem
    obtain ⟨cand,name⟩ := h.source a mem
    unfold Frames.named
    rw [← name]
    exact plain _ _ cand
  unfold Selection.grown
  extract_lets source atom known frames
  have empty : frames = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro f _
    apply List.filterMap_eq_nil_iff.mpr
    intro n _
    split
    · rename_i test
      simp only [Bool.and_eq_true] at test
      obtain ⟨⟨frame,cand⟩,_⟩ := test
      exact False.elim <| Bool.false_ne_true ((plain f n cand).symm.trans frame)
    · rfl
  have same : p.atoms.map (fun a => if Frames.named a.data then atom (a.file,a.data.index) else a) = p.atoms := by
    exact (Array.map_congr_left (g := id) fun a mem => by simp [no a mem]).trans (Array.map_id _)
  simp [empty,same]

/-- Supply the original knowledge proof directly in the frameless case. -/
theorem Selected.chose {σ τ υ : Type} {m : Meanings σ τ υ} {files : CoreLink.Files}
    {args : List String} {x : σ} {kept : Section → Bool} (h : Selected p) (c : Chosen)
    (plain : Frameless p.link.source) (linked : Linked m files args p) (knows : m.knows x p kept) :
    Chose m files args p (c.extra p) kept x :=
  ⟨linked,h.allowed c,by rw [h.unchanged c plain]; exact knows⟩

end LinkReference.Equivalence.DriverNoGrowth
