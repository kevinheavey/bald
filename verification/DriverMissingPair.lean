import DriverMissingPairSelection

/-! A missing R_X86_64_PC32 in the entry section. Refusal by the reference
uses the successful selection and the scan invariant directly, so it
does not depend on the archive exclusion in AsksSystemFor. -/
section
reach prepared from LinkReferenceSystemEquivalence in LinkReference.Equivalence
local notation "preparedImage" => prepared

namespace LinkReference.Equivalence.DriverGnuDomain.MissingPair
open SystemLink SystemLink.Meaning SystemLink.Stages LinkReference LinkEvaluate DriverMissingStrong
open DriverRouteEvidence.Witness (args j1)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
attribute [local cbv_opaque] LinkReference.System.named

evaluated pieces : List Atom := atoms.toArray.toList
evaluated code : Atom := pieces[0]!
def use : Reloc := ⟨3,2,2,-4,none,none⟩

theorem ordinary :
    program.options.kind = .exec ∧ program.options.machine = .x86 ∧
    program.options.lazy = false ∧ program.options.multiple = false ∧
    chosen.map (·.path) = ["a.o","b.o"] ∧ defs = [("_start",2),("f",2)] ∧
    chosen.all (fun file => file.symbols.all (·.binding != 2)) = true := by
  decide_cbv

theorem site : code.file = 0 ∧ code.data.index = 1 ∧ code.data.name = ".text" ∧
    code.data.relocs = #[use] ∧ (Chosen.original program code).relocs = #[use] ∧
    program.link.source.files[0]!.symbols[2]!.binding = 1 ∧
    program.link.source.files[0]!.symbols[2]!.location = .undefined ∧
    program.link.name (program.link.key code.file use.symbol) = "g" ∧
    program.link.source.globals[program.link.key code.file use.symbol]!.owner = .undefined := by
  decide_cbv

theorem rooted : RootUse program code use := by
  constructor
  · rw [← Array.mem_toList_iff,show program.atoms.toList = pieces from pieces_is]
    exact List.mem_cons_self
  · rw [site.2.2.2.1]; simp
  · cbv
  · cbv
  · rw [site.2.2.2.2.1]; simp
  · refine ⟨program.link.key 0 1,?_,0,?_⟩
    · unfold Chosen.roots
      apply List.mem_append_left
      apply List.mem_filterMap.mpr
      exact ⟨"_start",by left,by cbv⟩
    · cbv

theorem lacks : program.plan.lacks (program.link.key code.file use.symbol) = true := by cbv

theorem error : program.plan.relocation 0 code use =
    .error "a.o: undefined reference to `g'" := by cbv

theorem missing (direct : NoMembers) : Strict.Missing files args program code use :=
  ⟨.inl member,asks direct,rooted,lacks⟩

theorem clash (direct : NoMembers) : ClashesFor inv files args := (missing direct).clash

reach reference_steps prepare_scanned from LinkReferenceSystemEquivalence in LinkReference.Equivalence

theorem refused : referenceFor inv files args = none := by
  cases out : referenceFor inv files args with
  | none => rfl
  | some b =>
    obtain ⟨x,stage,notes,_,planned,_,_⟩ := reference_steps hands out
    have whole : j1.finish.icf = none := by kernel_rfl
    have same := plan_selects whole ((go_is _ _).symm.trans programs) planned
    obtain ⟨_,_,_,_,_,_,made⟩ := preparedImage whole planned
    have u : RootUse (Selection.ofPlan x.plan notes.named) code use := same.symm ▸ rooted
    obtain ⟨_,_,served⟩ := (prepare_scanned made).serves code u.atom use u.reloc u.real
    have no : (Selection.ofPlan x.plan notes.named).plan.lacks
        ((Selection.ofPlan x.plan notes.named).link.key code.file use.symbol) = false :=
      served.supplied
    rw [same,lacks] at no
    contradiction

/-- Restore f at the same site, keeping both paths and the command. -/
theorem repaired :
    DriverPositiveExample.PC.program.link.place
      (DriverPositiveExample.PC.program.link.key code.file use.symbol) = .inside 1 1 0 ∧
    DriverPositiveExample.PC.program.plan.lacks
      (DriverPositiveExample.PC.program.link.key code.file use.symbol) = false := by
  rw [site.1]
  decide_cbv

#print axioms clash
#print axioms refused
#print axioms error
#print axioms repaired
end LinkReference.Equivalence.DriverGnuDomain.MissingPair
end
