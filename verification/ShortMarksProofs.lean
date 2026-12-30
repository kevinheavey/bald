import ShortLibraryProofs
import SystemLinkNoteProofs

/-! Where the marks on a name come from, which decide whether the file insists on it: symbols of the objects, the command, or libraries. -/
namespace Short
open SystemLink (Choosing Loaded Note Resolved Global referenceName definedNames)

/-- What the symbols of an object say about a name. -/
structure Mentioned (c : Choosing) (n : String) (f i : Nat) : Prop where
  file : Loaded.object f ∈ c.order
  symbol : 1 ≤ i ∧ i < c.files[f]!.symbols.size
  global : c.files[f]!.symbols[i]!.binding ≠ 0

/-- This symbol insists on a definition, or is COMMON storage, which a definition can replace. -/
def Insists (c : Choosing) (n : String) (f i : Nat) : Prop := let s := c.files[f]!.symbols[i]!
  s.location = .undefined ∧ s.binding ≠ 2 ∧ referenceName s.name = n ∨ s.location = .common ∧ (definedNames s.name).headD s.name = n

variable {c : Choosing}

private theorem mentions_shape (f i : Nat) : ∃ seen : Nat → Nat, c.mentions f i =
    (c.files[f]!.symbols[i]!.notes c.machine c.files[f]! c.dropped[f]!).map fun n => {n with visibility := seen n.visibility} := by
  unfold Choosing.mentions
  extract_lets file s hidden seen
  exact ⟨seen,rfl⟩

private theorem insists_note {f i : Nat} {n : Note} (mem : n ∈ c.mentions f i) (strong : n.strong = true) :
    c.files[f]!.symbols[i]!.binding ≠ 0 ∧ Insists c n.name f i := by
  obtain ⟨seen,shape⟩ := mentions_shape (c := c) f i
  rw [shape] at mem
  obtain ⟨m,said,rfl⟩ := List.mem_map.mp mem
  clear mem shape
  have mem := said
  clear said
  unfold Insists
  dsimp only at strong ⊢
  generalize c.files[f]!.symbols[i]! = s at mem ⊢
  unfold SystemLink.InputSymbol.notes at mem
  split at mem
  · cases mem
  · rename_i global
    refine ⟨by simpa using global,?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at strong ⊢
      rcases strong with ⟨un,firm⟩ | common
      · exact .inl ⟨un,firm,by simp [un]⟩
      · exact .inr ⟨common,by simp [common]⟩
    · split at mem
      · cases mem
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
        cases strong

private theorem note_insists {f i : Nat} {n : String} (global : c.files[f]!.symbols[i]!.binding ≠ 0) (h : Insists c n f i) :
    ∃ m ∈ c.mentions f i, m.name = n ∧ m.strong = true := by
  obtain ⟨seen,shape⟩ := mentions_shape (c := c) f i
  rw [shape]
  unfold Insists at h
  dsimp only at h
  generalize same : c.files[f]!.symbols[i]! = s at h global ⊢
  unfold SystemLink.InputSymbol.notes
  rw [ite_eq_right (show ¬(s.binding == 0) = true by simpa using global)]
  refine ⟨_,List.mem_map_of_mem (List.mem_cons_self ..),?_⟩
  rcases h with ⟨un,firm,rfl⟩ | ⟨common,rfl⟩
  · simp [un,firm]
  · simp [common]

/-- An object or the command insists on a name exactly if a symbol does, or the command asks for it. -/
theorem strong_note {roots : List String} {n : String} :
    (∃ m ∈ Resolved.notes c roots, m.name = n ∧ m.strong = true) ↔ n ∈ roots ∨ ∃ f i, Mentioned c n f i ∧ Insists c n f i := by
  constructor
  · rintro ⟨m,mem,name,strong⟩
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨l,mr,rfl⟩ := List.mem_map.mp mem
      exact .inl (name ▸ mr)
    · obtain ⟨l,ml,mem⟩ := List.mem_flatMap.mp mem
      match l,mem with
      | .script,mem => cases mem
      | .shared l,mem =>
        unfold Loaded.notes SystemLink.SharedFile.notes at mem
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
        cases strong
      | .object f,mem =>
        obtain ⟨i,mi,mem⟩ := List.mem_flatMap.mp mem
        obtain ⟨global,insists⟩ := insists_note mem strong
        rw [name] at insists
        rw [List.mem_range'_1] at mi
        exact .inr ⟨f,i,⟨Array.mem_toList_iff.mp ml,by omega,global⟩,insists⟩
  · rintro (root | ⟨f,i,there,insists⟩)
    · exact ⟨{name := n, strong := true},List.mem_append_left _ (List.mem_map_of_mem root),rfl,rfl⟩
    · obtain ⟨m,mem,name,strong⟩ := note_insists there.global insists
      refine ⟨m,List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,Array.mem_toList_iff.mpr there.file,List.mem_flatMap.mpr ⟨i,?_,mem⟩⟩),name,strong⟩
      rw [List.mem_range'_1]
      have := there.symbol
      omega

theorem strong_from {r : Resolved} {roots : List String} (h : r.Noted c (Resolved.notes c roots)) {k : Nat} {g : Global} (at_ : r.globals[k]? = some g) :
    g.strong = true ↔ g.name ∈ roots ∨ ∃ f i, Mentioned c g.name f i ∧ Insists c g.name f i :=
  (h.marks at_).2.1.trans strong_note

/-- A library cannot do without the name exactly if a row of one says so. -/
theorem wanted_note {roots : List String} {n : String} : (∃ m ∈ Resolved.notes c roots, m.name = n ∧ m.wanted = true) ↔
    ∃ l, Loaded.shared l ∈ c.order ∧ ∃ y ∈ c.libraries[l]!.symbols, y.defined = false ∧ y.binding ≠ 2 ∧ y.wanted = n := by
  constructor
  · rintro ⟨n,mem,name,wanted⟩
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨m,mr,rfl⟩ := List.mem_map.mp mem
      cases wanted
    · obtain ⟨l,ml,mem⟩ := List.mem_flatMap.mp mem
      match l,mem with
      | .script,mem => cases mem
      | .object f,mem =>
        obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp mem
        obtain ⟨seen,shape⟩ := mentions_shape (c := c) f i
        rw [shape] at mem
        obtain ⟨m,said,rfl⟩ := List.mem_map.mp mem
        clear mem shape
        have mem := said
        clear said
        unfold SystemLink.InputSymbol.notes at mem
        split at mem
        · cases mem
        · rcases List.mem_cons.mp mem with rfl | mem
          · cases wanted
          · split at mem
            · cases mem
            · obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
              cases wanted
      | .shared l,mem =>
        unfold Loaded.notes SystemLink.SharedFile.notes at mem
        obtain ⟨y,my,rfl⟩ := List.mem_map.mp mem
        obtain ⟨my,open_⟩ := List.mem_filter.mp my
        simp only [Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at open_
        exact ⟨l,Array.mem_toList_iff.mp ml,y,Array.mem_toList_iff.mp my,open_.1,open_.2,name⟩
  · rintro ⟨l,ml,y,my,open_,firm,name⟩
    refine ⟨{name := y.wanted, wanted := true},List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,Array.mem_toList_iff.mpr ml,?_⟩),name,rfl⟩
    unfold Loaded.notes SystemLink.SharedFile.notes
    exact List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr my,by simp [open_,firm]⟩,rfl⟩

theorem wanted_from {r : Resolved} {roots : List String} (h : r.Noted c (Resolved.notes c roots)) {k : Nat} {g : Global} (at_ : r.globals[k]? = some g) :
    g.wanted = true ↔ ∃ l, Loaded.shared l ∈ c.order ∧ ∃ y ∈ c.libraries[l]!.symbols, y.defined = false ∧ y.binding ≠ 2 ∧ y.wanted = g.name :=
  (h.marks at_).2.2.2.trans wanted_note

end Short
