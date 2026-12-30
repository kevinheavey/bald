import SymbolEdge

/-! The section that a global keeps in a link that exports it. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure SymbolEdge
namespace ExportedSection
variable {σ : Type} [Foreign σ]

/-- The section of a definition, by the numbers of file and section. -/
def sectionOf (files : List bald_input_types.ObjectFile) : bald_resolve_types.Definition → Option (Nat × Nat)
  | .Section r => files[r.file.val]?.bind fun obj => (homeOf obj r.sym.val).map (r.file.val,·)
  | _ => none

/-- The section exists. A symbol of a broken file can name one that does not. -/
def There (files : List bald_input_types.ObjectFile) (n : Nat × Nat) : Prop :=
  ∃ obj, files[n.1]? = some obj ∧ n.2 < obj.sections.val.length

open Classical in
/-- A definition of default or protected visibility gives its section. Any other global gives none. -/
theorem exported_exact (files : Slice bald_input_types.ObjectFile) (global : bald_resolve_types.Global (σ := σ))
    (known : ∀ r, global.def = .Section r → ∃ obj s, files.val[r.file.val]? = some obj ∧ obj.symbols.val[r.sym.val]? = some s ∧
      (s.st_shndx.val = 0xffff → r.sym.val < obj.shndx_ext.val.length)) :
    ∃ o, bald_gc_state.exported_section files global = ok o ∧ o.map (fun s => (s.file.val,s.section.val)) =
      if global.visibility.val = 0 ∨ global.visibility.val = 3 then (sectionOf files.val global.def).filter (There files.val ·) else none := by
  obtain ⟨o,run,is⟩ := definition_exact files global.def known
  replace is : o.map (fun s => (s.file.val,s.section.val)) = sectionOf files.val global.def := by
    rw [is]
    clear is run
    revert known
    generalize global.def = d
    intro known
    cases d <;> rfl
  have wide (n : Std.U32) : (UScalar.cast .Usize n : Std.Usize).val = n.val := by simp
  unfold bald_gc_state.exported_section
  simp only [bald_resolve_types.Global.impl.visibility,bind_ok]
  have low : (0#uscalar : Std.U8).val = 0 := rfl
  have high : (3#uscalar : Std.U8).val = 3 := rfl
  split
  case h_3 a b =>
    have a : global.visibility.val ≠ 0 := fun h => a (UScalar.eq_of_val_eq (h.trans low.symm))
    have b : global.visibility.val ≠ 3 := fun h => b (UScalar.eq_of_val_eq (h.trans high.symm))
    exact ⟨none,by simp,by simp [a,b]⟩
  all_goals
    rename_i h
    have visible : global.visibility.val = 0 ∨ global.visibility.val = 3 := by
      rw [h]; first | exact .inl low | exact .inr high
    simp only [visible,ite_true,run,bind_ok]
    rw [← is]
    cases o with
    | none => exact ⟨none,by simp [core.option.Try.branch],rfl⟩
    | some n =>
      -- The file exists, as the definition names a symbol of it.
      obtain ⟨obj,file⟩ : ∃ obj, files.val[n.file.val]? = some obj := by
        cases shape : global.def with
        | Section r =>
          obtain ⟨obj,s,file,_⟩ := known r shape
          rw [shape] at is
          simp only [sectionOf,file,Option.bind_some] at is
          cases h : homeOf obj r.sym.val with
          | none => rw [h] at is; cases is
          | some k =>
            rw [h] at is
            have : n.file.val = r.file.val := congrArg Prod.fst (Option.some.inj is)
            exact ⟨obj,this ▸ file⟩
        | _ => rw [shape] at is; cases is
      obtain ⟨inside,at_⟩ := List.getElem?_eq_some_iff.mp file
      have load : Slice.index_usize files (UScalar.cast .Usize n.file) = ok obj := by
        rw [read _ _ (by rw [wide]; exact inside)]
        simp only [wide,at_]
      have there : There files.val (n.file.val,n.section.val) ↔ n.section.val < obj.sections.val.length := by
        simp [There,file]
      simp only [core.option.Try.branch,bind_ok,bald_input_types.InputSectionId.impl.section,bald_input_types.InputSectionId.impl.file,
        bald_input_types.SectionId.index,bald_input_types.FileId.index,load,core.bool.Bool.then_some]
      by_cases real : n.section.val < obj.sections.val.length
      · refine ⟨some n,?_,?_⟩
        · simp [UScalar.lt_equiv,real]
        · simp [Option.filter,there,real]
      · refine ⟨none,?_,?_⟩
        · simp [UScalar.lt_equiv,real]
        · simp [Option.filter,there,real]

#print axioms exported_exact
end ExportedSection
