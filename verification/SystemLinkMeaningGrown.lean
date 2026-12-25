import SystemLinkMeaning

/-! What the sections are that a file can have besides the program (`Selection.allows`), for proofs that use `Means`. -/
namespace SystemLink.Meaning
open Std

/-- One of these sections. -/
structure Selection.Spare (p : Selection) (extra : List Section) (s : Section) (d : Contribution) : Prop where
  read : ∃ file, p.link.source.files[s.1]? = some file ∧ file.sections[s.2]? = some d
  index : d.index = s.2
  /-- It is loaded, and its COMDAT group did not lose. -/
  loaded : Live.candidate p.link.source s.1 s.2 = true
  /-- The program does not have it already. -/
  new : p.sections.contains s = false
  included : d.flags &&& 0x80000000 = 0
  /-- No constructor or destructor, no note, nothing to retain. -/
  quiet : Live.implicit d = false
  frameless : Frames.named d = false
  clones : d.name ≠ ".tm_clone_table"
  /-- The program does not walk over the sections of this name. -/
  open_ : p.enclosed.contains (outputName d.name) = false
  /-- With SHF_LINK_ORDER, the section that it describes is in the file. -/
  described : d.flags &&& 0x80 = 0 ∨ p.sections.contains (s.1,d.link) = true ∨ (HashSet.ofList extra).contains (s.1,d.link) = true

theorem Selection.allows_spare {p : Selection} {extra : List Section} (ok : p.allows extra = true) {s : Section} (mem : s ∈ extra) :
    p.options.gc = true ∧ ∃ d, p.Spare extra s d := by
  unfold allows at ok
  simp only [Bool.or_eq_true,List.isEmpty_iff,Bool.and_eq_true,List.all_eq_true] at ok
  rcases ok with none_ | ⟨⟨gc,_⟩,all⟩
  · subst none_; cases mem
  refine ⟨gc,?_⟩
  have one := all s mem
  unfold spare at one
  simp only [Option.any_eq_true] at one
  obtain ⟨file,hf,d,hd,one⟩ := one
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',bne_iff_ne] at one
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩,g⟩,h⟩,i⟩,j⟩ := one
  exact ⟨d,⟨file,hf,hd⟩,a,b,c,e,f,g,h,i,by simpa [or_assoc] using j⟩

/-- Without `--gc-sections` there are none. -/
theorem Selection.allows_nil {p : Selection} {extra : List Section} (ok : p.allows extra = true) (all : p.options.gc = false) : extra = [] := by
  cases extra with
  | nil => rfl
  | cons s l => exact absurd (allows_spare ok (List.mem_cons_self ..)).1 (by simp [all])

theorem Selection.grown_whole {p : Selection} (extra : List Section) (all : p.options.gc = false) : p.grown extra = p := by
  simp [grown,all]

/-- Every section of the program is there, unwind records in one piece. -/
theorem Selection.grown_has {p : Selection} (extra : List Section) {a : Atom} (mem : a ∈ p.atoms) :
    ∃ b ∈ (p.grown extra).atoms, b = a ∨ Frames.named a.data = true ∧
      b = ⟨a.file,p.link.source.files[a.file]!.sections[a.data.index]!⟩ := by
  unfold grown
  split
  · exact ⟨a,mem,.inl rfl⟩
  · refine ⟨_,Array.mem_append_left _ (Array.mem_map_of_mem mem),?_⟩
    split
    · rename_i h; exact .inr ⟨h,rfl⟩
    · exact .inl rfl

/-- So is each of the others. -/
theorem Selection.grown_extra {p : Selection} {extra : List Section} (gc : p.options.gc = true) {s : Section} (mem : s ∈ extra) :
    ⟨s.1,p.link.source.files[s.1]!.sections[s.2]!⟩ ∈ (p.grown extra).atoms := by
  unfold grown
  simp only [gc,Bool.not_true,Bool.false_eq_true,ite_false]
  refine Array.mem_append_right _ (List.mem_toArray.mpr (List.mem_map.mpr ⟨s,List.mem_append_right _ mem,rfl⟩))

#print axioms Selection.allows_spare
#print axioms Selection.grown_has
end SystemLink.Meaning
