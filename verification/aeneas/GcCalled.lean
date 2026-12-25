import GcSelected
import MarkerTable

/-! Stage 82: the numbers that the search for `__start_x` gives to names and symbols, from the list that Bald makes of these markers. -/
namespace BaldStage
open LinkObjects LinkReference Relr.Elf Relr.Elf.Objects
open bald_gc_closure (GcGraphView)
open bald_gc_closure.bald_gc_pre.markers (Markers)
variable {σ : Type} [bald_output_apply_types.Foreign σ] {τ : Type} [bald_gc_closure.Foreign τ]
  {υ : Type} [bald_gc_start_stop.Foreign υ] [bald_gc_start_stop.Calls υ]

/-- The names of `defined_markers`, as the reference has them. -/
def spelled (n : bald_gc_start_stop.Names) : List (List Nat) := n.list.val.map DefinedMarker.bytes

/-- `answers` in `Selected`: the table of `defined_markers` answers with the number of a name. The walks ask it with `Names::number`. -/
theorem numbered_answers {n : bald_gc_start_stop.Names} (good : DefinedMarker.Numbered n) {names_ : bald_gc_start_stop.selection.Wanted bald_gc_start_stop.Names}
    (asks : names_.number = bald_gc_start_stop.Names.Insts.Bald_gc_start_stopSelectionWanted.number) : Answers names_ n (spelled n) :=
  fun text => by rw [asks]; exact DefinedMarker.number_exact n good text

/-- The list of the markers in the two translations, and what stage 81 says of the names. The driver sorts the list for the search. -/
structure Started (r : bald_gc_start_stop.bald_resolve_types.Resolution (σ := υ)) (n : bald_gc_start_stop.Names) (m : Markers)
    (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ) : Prop where
  numbered : DefinedMarker.Numbered n
  good : MarkerRefs.Good m
  listed : ∃ rows, DefinedMarker.Listed r r.start_stop_defined.val n rows ∧
    ∀ g k : Nat, (g,k) ∈ MarkerRefs.rowsOf m ↔ ∃ p ∈ rows, Aeneas.Std.UScalar.val (ty := .U32) p.1 = g ∧ p.2.val = k
  /-- A marker stands for sections with an identifier as their name, so not for a table of constructors. -/
  ordinary : ∀ gi ∈ r.start_stop_defined.val, ∀ x, DefinedMarker.Marks r gi x → LinkArrays.family x = none
  /-- The global of a symbol has its name, without a version that the symbol does not ask for. -/
  same : ∀ file old f u sym y ids (id : bald_output_apply_types.bald_input_types.GlobalId) g text, Holds raw file old f → us[file]? = some u →
    b.files[file]? = some ids → f.symbols[sym]? = some y → u.file.first_global.val ≤ sym → ids[sym - u.file.first_global.val]? = some id →
    r.globals.val[id.val]? = some g → bald_gc_start_stop.bald_resolve_types.Global.impl.name g = .ok text →
      Edited.base y.name = Edited.base (DefinedMarker.bytes text)
  /-- The link defines `__start_x` if nothing else does and there is a section `x`. -/
  made : ∀ file old f u sym y ids (id : bald_output_apply_types.bald_input_types.GlobalId) g x stop, Holds raw file old f → us[file]? = some u →
    b.files[file]? = some ids → f.symbols[sym]? = some y → u.file.first_global.val ≤ sym → ids[sym - u.file.first_global.val]? = some id →
    b.globals[id.val]? = some g → Open g.def → Edited.Renames (SectionBounds.spelling x stop) y.name → sectionIdentifier x = true →
    (∃ n old' f' s', Shows raw n old' f' s' x ∧ b.dropped n.1 n.2 ≠ true) →
      ∃ gi ∈ r.start_stop_defined.val, Aeneas.Std.UScalar.val (ty := .U32) gi = id.val ∧ DefinedMarker.Marks r gi x

private theorem lookup_mem {m : Markers} (good : MarkerRefs.Good m) {g k : Nat} : MarkerRefs.lookup (MarkerRefs.rowsOf m) g = some k ↔ (g,k) ∈ MarkerRefs.rowsOf m := by
  have rising := good.rising
  generalize MarkerRefs.rowsOf m = rows at rising
  unfold MarkerRefs.lookup
  constructor
  · intro h
    obtain ⟨p,found,rfl⟩ := Option.map_eq_some_iff.mp h
    have key := List.find?_some found
    obtain rfl : p.1 = g := by simpa using key
    exact List.mem_of_find?_eq_some found
  · intro mem
    cases found : rows.find? (·.1 = g) with
    | none => exact (List.find?_eq_none.mp found _ mem (by simp)).elim
    | some p =>
      have key : p.1 = g := by simpa using List.find?_some found
      have distinct : (rows.map (·.1)).Nodup := rising.imp Nat.ne_of_lt
      have inj := List.inj_on_of_nodup_map distinct
      rw [inj (List.mem_of_find?_eq_some found) mem key]; rfl

variable {r : bald_gc_start_stop.bald_resolve_types.Resolution (σ := υ)} {n : bald_gc_start_stop.Names} {m : Markers}
  {raw : List ByteArray} {us : List (Parsed σ)} {b : Binding σ}

/-- `Called` for the numbers that the search uses. -/
theorem Started.called (h : Started r n m raw us b) {file : Nat} {old : ByteArray} {f : FileInfo} (holds : Holds raw file old f) {u : Parsed σ}
    (parsed : us[file]? = some u) {obj : GcFile τ} (first : u.file.first_global.val = obj.first_global.val)
    (globals : ∀ sym y, f.symbols[sym]? = some y → (y.binding ≠ 0 ↔ obj.first_global.val ≤ sym))
    {ids : List bald_output_apply_types.bald_input_types.GlobalId} (has : b.files[file]? = some ids)
    {ids' : List bald_gc_closure.bald_input_types.GlobalId}
    (alike : ids.map (fun g => Aeneas.Std.UScalar.val (ty := .U32) g) = ids'.map (fun g => Aeneas.Std.UScalar.val (ty := .U32) g)) :
    Called raw us b (spelled n) file f obj (MarkerRefs.markOf m obj.first_global.val ids') := by
  obtain ⟨rows,listed,same⟩ := h.listed
  have number {sym k} (low : obj.first_global.val ≤ sym) : MarkerRefs.markOf m obj.first_global.val ids' sym = some k ↔
      ∃ id, ids[sym - u.file.first_global.val]? = some id ∧ ∃ p ∈ rows, Aeneas.Std.UScalar.val (ty := .U32) p.1 = Aeneas.Std.UScalar.val (ty := .U32) id ∧ p.2.val = k := by
    have at_ := congrArg (·[sym - obj.first_global.val]?) alike
    simp only [List.getElem?_map] at at_
    unfold MarkerRefs.markOf
    rw [ite_eq_left low,first]
    constructor
    · intro found
      obtain ⟨g,there,found⟩ := Option.bind_eq_some_iff.mp found
      rw [there] at at_
      obtain ⟨id,here,eq⟩ := Option.map_eq_some_iff.mp at_
      refine ⟨id,here,?_⟩
      rw [eq]
      exact (same _ _).mp ((lookup_mem h.good).mp found)
    · rintro ⟨id,here,p,mem,eq,rfl⟩
      rw [here] at at_
      obtain ⟨g,there,eq'⟩ := Option.map_eq_some_iff.mp at_.symm
      rw [there]
      exact (lookup_mem h.good).mpr ((same _ _).mpr ⟨p,mem,eq.trans eq'.symm,rfl⟩)
  refine ⟨globals,?_,?_⟩
  · intro sym y g x stop row global named bound open_ word shown
    have low := (globals sym y row).mp global
    unfold Binding.of at bound
    simp only [parsed,has,Option.bind_eq_bind,Option.bind_some] at bound
    rw [ite_eq_right (by omega)] at bound
    obtain ⟨id,here,at_⟩ := Option.bind_eq_some_iff.mp bound
    obtain ⟨gi,mem,eq,marks⟩ := h.made file old f u sym y ids id g x stop holds parsed has row (by omega) here at_ open_ named word shown
    obtain ⟨k,mr,name_⟩ := listed.2 gi mem x marks
    exact ⟨k.val,(number low).mpr ⟨id,here,_,mr,eq,rfl⟩,name_⟩
  · intro sym y k row found
    have low : obj.first_global.val ≤ sym := by
      by_contra bad
      unfold MarkerRefs.markOf at found
      rw [ite_eq_right bad] at found
      cases found
    obtain ⟨id,here,p,mem,eq,rfl⟩ := (number low).mp found
    obtain ⟨inside,x,marks,name_⟩ := listed.1 p.1 p.2 mem
    have family := h.ordinary p.1 inside x marks
    obtain ⟨g,text,_,at_,_,_,named,selects,_⟩ := marks
    have base := h.same file old f u sym y ids id g text holds parsed has row (by omega) here (by rw [← eq]; exact at_) named
    rcases selects.2 with is | is
    · exact ⟨x,false,name_,by rw [base,is,SectionBounds.spelling,family]; rfl⟩
    · exact ⟨x,true,name_,by rw [base,is,SectionBounds.spelling,family]; rfl⟩

#print axioms numbered_answers
#print axioms Started.called
end BaldStage
