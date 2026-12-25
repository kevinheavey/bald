import SkippedLibraries
import DsoProvider

/-! The library that an import has after `--as-needed`, in Bald and in the reference. This joins two translations: how Bald settles an import, and how it looks a
name up in one library. -/
open Aeneas Aeneas.Std Result
open SystemLink (SharedFile Outlook)
namespace KeptLibraries
open _root_.bald_dynamic (Looks Marks Of letters doubled)
open bald_dso_selection_policy (place Takes Lacks importType)
open _root_.bald_dso_selection_policy.bald_input_types (DsoId)

abbrev Found := _root_.bald_dynamic.bald_dso_definitions.DsoSym

/-- One structure of Rust has two translations. This takes a value of the one to the other. -/
def record (d : Found) : _root_.bald_dso_selection_policy.bald_dso_definitions.DsoSym :=
  ⟨d.other,d.weak,d.«protected»,d.readonly,d.sym_type,d.first_version,d.shndx,d.size,d.value,d.version⟩

variable {μ : Type} [_root_.bald_dso_selection_policy.Foreign μ] {σ : Type} [_root_.bald_dynamic.Foreign σ] [_root_.bald_dynamic.Calls σ]

/-- What the lookups answer is what `SharedObject::definition` returns, in the other translation. -/
def Answers (library : _root_.bald_dso_selection_policy.bald_dynamic.SharedObject (σ := μ) → _root_.bald_dynamic.SharedObject (σ := σ))
    (has : _root_.bald_dso_selection_policy.bald_dynamic.SharedObject (σ := μ) → Option _root_.bald_dso_selection_policy.bald_dso_definitions.DsoSym) (text : Slice Std.U8) : Prop :=
  ∀ u o, (library u).definition text = ok o → has u = o.map record

/-- **After `--as-needed`, an import has the first library that is left and supplies the name**, as the reference reads those libraries, and its record is about the symbol
that the reference takes. If none supplies the name, the import has no library. `Takes` is what `settles` says of Bald's `settled_metadata`. -/
theorem kept_library {library : _root_.bald_dso_selection_policy.bald_dynamic.SharedObject (σ := μ) → _root_.bald_dynamic.SharedObject (σ := σ)}
    {has} {text : Slice Std.U8} (answers : Answers library has text) {dsos : List (_root_.bald_dso_selection_policy.bald_dynamic.SharedObject (σ := μ))}
    {retained : List DsoId} {files : List SharedFile}
    (looks : List.Forall₂ (fun id file => ∃ u, dsos[place id]? = some u ∧ Looks (library u) file) retained files)
    (clean : 0#u8 ∉ text.val) (single : doubled text.val = none) {o : Outlook} (free : letters text.val ∉ o.supplied) {out}
    (takes : Takes dsos has retained out) :
    ((show Std.U32 from out.1).val = 0 ∧ ∀ file ∈ files, file.supplier o (letters text.val) = none) ∨
      ∃ (k : Nat) (id : DsoId) (u : _) (file : SharedFile) (d : Found), retained[k]? = some id ∧ dsos[place id]? = some u ∧ files[k]? = some file ∧
        (∀ file' ∈ files.take k, file'.supplier o (letters text.val) = none) ∧ (show Std.U32 from out.1).val = place id + 1 ∧
        out.2 = (importType (record d),d.size) ∧
        (Marks file d (letters text.val) ∨ ∃ s, file.supplier o (letters text.val) = some s ∧ Of (library u) file d s) := by
  have pair (k : Nat) (file) (at_ : files[k]? = some file) : ∃ id u, retained[k]? = some id ∧ dsos[place id]? = some u ∧ Looks (library u) file := by
    obtain ⟨inside,is⟩ := List.getElem?_eq_some_iff.mp at_
    have low : k < retained.length := by rw [looks.length_eq]; exact inside
    obtain ⟨u,lib,look⟩ := (List.forall₂_iff_get.mp looks).2 k low inside
    rw [List.get_eq_getElem] at lib look
    change Looks (library u) files[k] at look
    rw [is] at look
    exact ⟨_,u,List.getElem?_eq_getElem low,lib,look⟩
  -- A library without a definition doesn't supply the name.
  have quiet {k : Nat} {file} (at_ : files[k]? = some file) (no : ∀ id, retained[k]? = some id → Lacks dsos has id) : file.supplier o (letters text.val) = none := by
    obtain ⟨id,u,here_,lib,look⟩ := pair k file at_
    rcases _root_.bald_dynamic.looked_up look clean single free with ⟨_,none_⟩ | ⟨d,run,_⟩
    · exact none_
    · have := no id here_ u lib
      rw [answers u _ run] at this
      cases this
  rcases takes with ⟨zero,_,none_⟩ | ⟨k,id,u,d,at_,lib,yes,source,rest,early⟩
  · refine .inl ⟨zero,fun file mem => ?_⟩
    obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp mem
    exact quiet at_ fun id here_ => none_ id (List.mem_of_getElem? here_)
  · have low : k < files.length := by rw [← looks.length_eq]; exact (List.getElem?_eq_some_iff.mp at_).1
    have there := List.getElem?_eq_getElem low
    obtain ⟨id',u',same,lib',look⟩ := pair k _ there
    cases at_.symm.trans same
    cases lib.symm.trans lib'
    rcases _root_.bald_dynamic.looked_up look clean single free with ⟨run,_⟩ | ⟨d',run,is⟩
    · rw [answers u _ run] at yes; cases yes
    · rw [answers u _ run] at yes
      cases yes
      refine .inr ⟨k,id,u,_,d',at_,lib,there,fun file mem => ?_,source,rest,is⟩
      obtain ⟨j,here_⟩ := List.mem_iff_getElem?.mp mem
      rw [List.getElem?_take] at here_
      split at here_
      · rename_i less
        exact quiet here_ fun x at_x => early j less x at_x
      · cases here_

#print axioms kept_library
end KeptLibraries
