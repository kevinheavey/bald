import DriverProductionApplyTables

/-! Section.new does not need even termination of discarded::tombstone
for an allocated section. Apply.new_settled asks for it uniformly. Use
the latter under a change of that one operation, and prove the actual
call is unchanged, including in an environment where it would fail. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open bald_input_types bald_output_apply_types
namespace DriverProductionApplyTables

variable {σ : Type} [Foreign σ] [ops : ForeignCalls σ]
    {o : SystemLink.Options} {files : Slice (File σ)} {l : RelocationLayout (σ := σ)}
    {f : File σ} {j : Job} {h : bald_elf_abi.Shdr}

/-- Slot 22 of this catalog entry is discarded::tombstone. -/
@[instance_reducible] private def quiet (ops : ForeignCalls σ) : ForeignCalls σ :=
  { ops with function22 := fun _ _ _ _ => ok none }

set_option linter.unusedSimpArgs false in
private theorem unchanged (resolution : bald_resolve_types.Resolution (σ := σ))
    (src : Slice Std.U8) (base : Std.Usize)
    (header : f.obj.sections.val[j.section.section.val]? = some h)
    (alloc : h.sh_flags &&& 2#u64 ≠ 0#u64) (view : RelocationLayout (σ := σ)) :
    Section.new false view.lld j f.obj resolution view src base =
      @Section.new σ _ (quiet ops) false view.lld j f.obj resolution view src base := by
  have a : Slice.index_usize f.obj.sections (UScalar.cast .Usize j.section.section) = ok h := by
    simp [Slice.index_usize, Apply.number, header]
  have mask : bald_elf_types.SHF_ALLOC = ok 2#u64 := by unfold bald_elf_types.SHF_ALLOC; rfl
  simp only [Section.new, InputSectionId.impl.file, FileId.index, InputSectionId.impl.section, SectionId.index, a, mask, lift, bind_ok,
    bind_tc_ok, alloc, decide_false, find_tombstone, Bool.false_eq_true, ite_false]
  rfl

/-- The dispatch test and the translated initialization with the original
foreign calls. Neither LLD's debug constructor nor GNU tombstones are needed. -/
theorem allocated (static : o.static = true) (gnu : o.lazy = false) (calls : Queries l)
    (file : files.val[j.section.file.val]? = some f)
    (header : f.obj.sections.val[j.section.section.val]? = some h)
    (alloc : h.sh_flags &&& 2#u64 ≠ 0#u64) (d : DeletionMap σ)
    (resolution : bald_resolve_types.Resolution (σ := σ)) (src : Slice Std.U8) (base : Std.Usize) :
    let view := snapshot o d files l
    mergeFirst view h.sh_flags = false ∧ view.lld = false ∧
    ∃ S, Section.new false false j f.obj resolution view src base = ok S ∧ Initialized S view j f base := by
  let view := snapshot o d files l
  have mode : view.lld = false := gnu
  have same := unchanged resolution src base header alloc view
  rw [mode] at same
  have bound := (List.getElem?_eq_some_iff.mp header).1
  let d' : @DeletionMap σ _ (quiet ops) := @DeletionMap.mk σ _ (quiet ops) d.make d.empty d.read
  have ret : @Returns σ _ (quiet ops) l := @Returns.mk σ _ (quiet ops) l (@Queries.mk σ _ (quiet ops) l calls.folded calls.dtp) (fun _ _ => ⟨none, rfl⟩)
  have aux : ∃ S, Section.new false false j f.obj resolution view src base = ok S ∧
      @Initialized σ _ (quiet ops) S view j f base := by
    obtain ⟨S, made, ready⟩ := @initialized σ _ (quiet ops) o files l f j
      static gnu ret file bound d' resolution src base false
    refine ⟨S, same.trans ?_, ready⟩
    change @Section.new σ _ (quiet ops) false view.lld j f.obj resolution view src base = ok S at made
    rw [mode] at made
    exact made
  obtain ⟨S, made, ⟨⟨a,b,c,e,g,k,m,n,p,q,r,s,t⟩,job,layout,start,values,flags⟩⟩ := aux
  exact ⟨by simp [mergeFirst, alloc], gnu, S, made,
    ⟨⟨a,b,c,e,g,k,m,n,p,q,r,s,t⟩,job,layout,start,values,flags⟩⟩

#print axioms allocated

end DriverProductionApplyTables
