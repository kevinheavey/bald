import GcMarkers
import SelectedSections

/-! Stage 82: what a marker such as `__start_x` selects, as `Referred` wants it. -/
namespace BaldStage
open LinkReference Relr.Elf Relr.Elf.Objects
open bald_gc_start_stop (selection.Wanted selection.Selection)
variable {υ : Type} [bald_gc_start_stop.Foreign υ] [bald_gc_start_stop.Calls υ] {N : Type}

/-- The walk over one file for these names, and what the parsed file says of its sections. `lengths` holds the lengths of the names. -/
structure Walked (names_ : selection.Wanted N) (list : N) (names : List (List Nat)) (raw : List ByteArray) (file : Nat)
    (found : List (Aeneas.Std.Usize × Aeneas.Std.U32)) (o : bald_gc_start_stop.bald_input_types.ObjectFile (σ := υ)) (old : ByteArray)
    (f : FileInfo) : Prop where
  holds : Holds raw file old f
  walk : ∃ lengths s, SelectedSections.Tables names_ o list lengths ∧ selection.Selection.start names_ o list true lengths = .ok s ∧
    SelectedSections.Walk names_ o list s found
  room : o.sections.val.length + 8 ≤ Aeneas.Std.Usize.max
  headers : List.Forall₂ (fun h s => h.sh_flags.val = s.flags) o.sections.val f.sections.toList
  /-- The name that Bald reads is that of the reference. -/
  spells : ∀ (i : Aeneas.Std.Usize) s called, f.sections[i.val]? = some s → s.flags &&& 2 ≠ 0 → Edited.called old f s = some called →
    ∃ text, bald_gc_start_stop.bald_input_types.ObjectFile.section_name_at o i = .ok text ∧ text.val.map (·.val) = called

/-- The table of names answers with the number of a name in the list. -/
def Answers (names_ : selection.Wanted N) (list : N) (names : List (List Nat)) : Prop :=
  ∀ text, ∃ r, names_.number list text = .ok r ∧ ∀ n : Aeneas.Std.U32, r = some n ↔ names[n.val]? = some (text.val.map (·.val))

/-- The walk over a file finds each loaded section with one of the names, and no other. -/
theorem Walked.exact {names_ : selection.Wanted N} {list : N} {names : List (List Nat)} (answers : Answers names_ list names) {raw : List ByteArray}
    {file : Nat} {found : List (Aeneas.Std.Usize × Aeneas.Std.U32)} {o : bald_gc_start_stop.bald_input_types.ObjectFile (σ := υ)} {old : ByteArray}
    {f : FileInfo} (w : Walked names_ list names raw file found o old f) {i : Aeneas.Std.Usize} {n : Aeneas.Std.U32} {s : Objects.Section}
    {called : List Nat} (at_ : f.sections[i.val]? = some s) (named : Edited.called old f s = some called) :
    (i,n) ∈ found ↔ s.flags &&& 2 ≠ 0 ∧ names[n.val]? = some called := by
  obtain ⟨lengths,start,tables,ran,walk⟩ := w.walk
  rw [(SelectedSections.chosen names_ o list true lengths w.room tables ran walk).2 i n]
  have inside := (Array.getElem?_eq_some_iff.mp at_).choose
  have len := w.headers.length_eq
  simp only [Array.length_toList] at len
  have low : i.val < o.sections.val.length := by omega
  have flags := (List.forall₂_iff_get.mp w.headers).2 i.val low (by simpa using inside)
  simp only [List.get_eq_getElem,Array.getElem_toList,(Array.getElem?_eq_some_iff.mp at_).choose_spec] at flags
  have row : o.sections.val[i.val]? = some o.sections.val[i.val] := List.getElem?_eq_getElem low
  have alloc : SelectedSections.alloc o.sections.val[i.val] = true ↔ s.flags &&& 2 ≠ 0 := by
    unfold SelectedSections.alloc
    rw [bne_iff_ne,ne_eq,Aeneas.Std.UScalar.eq_equiv,Aeneas.Std.UScalar.val_and,flags]
    rfl
  constructor
  · rintro ⟨⟨h,there,on⟩,h',text,_,_,read,number⟩
    obtain rfl := Option.some.inj (row.symm.trans there)
    have on := alloc.mp on
    refine ⟨on,?_⟩
    obtain ⟨text',read',is⟩ := w.spells i s called at_ on named
    obtain rfl : text = text' := by simpa using read.symm.trans read'
    obtain ⟨r,ran',exact_⟩ := answers text
    obtain rfl : some n = r := by simpa using number.symm.trans ran'
    rw [← is]
    exact (exact_ n).mp rfl
  · rintro ⟨on,name_⟩
    obtain ⟨text,read,is⟩ := w.spells i s called at_ on named
    obtain ⟨r,ran',exact_⟩ := answers text
    obtain rfl := (exact_ n).mpr (by rw [is]; exact name_)
    exact ⟨⟨_,row,alloc.mpr on⟩,_,text,row,.inl rfl,read,ran'⟩

/-- The sections of each name, from the walks over all files. -/
structure Selected (names_ : selection.Wanted N) (list : N) (names : List (List Nat)) (raw : List ByteArray) (targets : List (List GcSection))
    (υ : Type) [bald_gc_start_stop.Foreign υ] [bald_gc_start_stop.Calls υ] : Prop where
  answers : Answers names_ list names
  count : targets.length = names.length
  few : names.length < 2^32 ∧ raw.length < 2^32
  each : ∀ (file : GcFileId), file.val < raw.length → ∃ found, ∃ o : bald_gc_start_stop.bald_input_types.ObjectFile (σ := υ), ∃ old f,
    Walked names_ list names raw file.val found o old f ∧ ∀ (k : Nat) (T : List GcSection), targets[k]? = some T → ∀ t : GcSection, t.file = file →
      (t ∈ T ↔ ∃ i n, (i,n) ∈ found ∧ n.val = k ∧ t.section.val = i.val)

variable {names_ : selection.Wanted N} {list : N} {names : List (List Nat)} {raw : List ByteArray} {targets : List (List GcSection)}

/-- `picks` in `Referrers.referred`: a name selects each section `x`. -/
theorem Selected.picks (h : Selected names_ list names raw targets υ) {k : Nat} {x : List Nat} (name_ : names[k]? = some x) :
    ∃ T : List GcSection, targets[k]? = some T ∧ ∀ n old f s, Shows raw n old f s x → ∃ t ∈ T, spot t = n := by
  have inside := (List.getElem?_eq_some_iff.mp name_).choose
  refine ⟨_,List.getElem?_eq_getElem (by rw [h.count]; exact inside),fun n old f s shows => ?_⟩
  have here := (List.getElem?_eq_some_iff.mp shows.holds.1).choose
  have few := h.few
  obtain ⟨fi,fi_⟩ : ∃ x : GcFileId, x.val = n.1 := ⟨⟨BitVec.ofNat 32 n.1⟩,Nat.mod_eq_of_lt (by omega)⟩
  have low := numbered shows.holds.2 shows.here
  rw [shows.index] at low
  obtain ⟨sec,is⟩ : ∃ sec : Aeneas.Std.U32, sec.val = n.2 := ⟨⟨BitVec.ofNat 32 n.2⟩,Nat.mod_eq_of_lt (by omega)⟩
  obtain ⟨found,o,old',f',walked,exact_⟩ := h.each fi (by rw [fi_]; exact here)
  obtain ⟨rfl,rfl⟩ := (fi_ ▸ walked.holds).same shows.holds
  obtain ⟨num,num_⟩ : ∃ num : Aeneas.Std.U32, num.val = k := ⟨⟨BitVec.ofNat 32 k⟩,Nat.mod_eq_of_lt (by omega)⟩
  have wide : (Aeneas.Std.UScalar.cast .Usize sec : Aeneas.Std.Usize).val = n.2 := by rw [Aeneas.Std.U32.cast_Usize_val_eq]; exact is
  refine ⟨⟨fi,sec⟩,(exact_ k _ (List.getElem?_eq_getElem _) ⟨fi,sec⟩ rfl).mpr ⟨.cast .Usize sec,num,?_,num_,by rw [wide]; exact is⟩,?_⟩
  · exact (walked.exact h.answers (by rw [wide]; exact low.2.1) shows.named).mpr ⟨shows.loaded,by rw [num_]; exact name_⟩
  · unfold spot
    exact Prod.ext fi_ is

/-- `picked` in `Referrers.referred`: and no other. The link has no section with SHF_EXCLUDE and such a name. -/
theorem Selected.picked (h : Selected names_ list names raw targets υ)
    (plain : ∀ file old f s x, Holds raw file old f → s ∈ f.sections.toList → s.flags &&& 2 ≠ 0 → x ∈ names → Edited.called old f s = some x →
      s.flags &&& 0x80000000 = 0 ∧ Edited.lasting s = true)
    (read : ∀ file old f s, Holds raw file old f → s ∈ f.sections.toList → ∃ x, Edited.called old f s = some x)
    (inside : ∀ T ∈ targets, ∀ t ∈ T, ∃ old f, Holds raw t.file.val old f ∧ t.section.val < f.sections.size) {k : Nat} {x : List Nat} {T : List GcSection}
    (name_ : names[k]? = some x) (at_ : targets[k]? = some T) {t : GcSection} (mem : t ∈ T) :
    ∃ old f s, Shows raw (spot t) old f s x ∧ Edited.lasting s = true := by
  obtain ⟨old,f,holds,low⟩ := inside T (List.mem_of_getElem? at_) t mem
  obtain ⟨found,o,old',f',walked,exact_⟩ := h.each t.file (List.getElem?_eq_some_iff.mp holds.1).choose
  obtain ⟨rfl,rfl⟩ := walked.holds.same holds
  obtain ⟨i,n,mf,rfl,is⟩ := (exact_ k T at_ t rfl).mp mem
  have there : f'.sections[t.section.val]? = some f'.sections[t.section.val] := Array.getElem?_eq_getElem low
  have ms : f'.sections[t.section.val] ∈ f'.sections.toList := by simp
  obtain ⟨called,named⟩ := read _ _ _ _ holds ms
  obtain ⟨on,same⟩ := (walked.exact h.answers (by rw [← is]; exact there) named).mp mf
  obtain rfl := Option.some.inj (name_.symm.trans same)
  obtain ⟨stays,lasts⟩ := plain _ _ _ _ x holds ms on (List.mem_of_getElem? name_) named
  exact ⟨_,_,_,⟨holds,ms,Edited.read_sections holds.2 there,on,stays,named⟩,lasts⟩

#print axioms Walked.exact
#print axioms Selected.picks
#print axioms Selected.picked
end BaldStage
