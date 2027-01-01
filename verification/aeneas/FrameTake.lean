import FrameRender

/-! Which relocations of its section a record gets. -/
open Aeneas Aeneas.Std Result bald_output_eh_record
namespace FrameTake

/-- What a list of relocations holds, in either of its forms. -/
structure Rows (r : bald_reloc_records.Relocations) (l : List bald_elf_abi.Rela) : Prop where
  count : ∃ n, r.len = ok n ∧ n.val = l.length
  at_ : ∀ (i : Std.Usize) x, l[i.val]? = some x → r.at i = ok x

set_option linter.unusedSimpArgs false in
theorem decodes (x : bald_reloc_records.CompactRela) : ∃ y, x.decode = ok y := by
  exact ⟨⟨⟨((x.bv.setWidth 32) >>> 10).setWidth 64⟩,⟨x.bv &&& bald_reloc_records.CompactRela.INFO.bv⟩,
    ⟨x.bv.sshiftRight 48⟩⟩,by straight [bald_reloc_records.CompactRela.decode]⟩

/-- The relocations of a form. -/
noncomputable def held : bald_reloc_records.Relocations → List bald_elf_abi.Rela
  | .Full rows => rows.val
  | .Compact rows => rows.val.map fun x => (decodes x).choose

theorem rows (r : bald_reloc_records.Relocations) : Rows r (held r) := by
  cases r with
  | Full rows =>
    refine ⟨⟨Slice.len rows,rfl,by simp [held]⟩,fun i x h => ?_⟩
    have h : rows.val[i.val]? = some x := h
    simp only [bald_reloc_records.Relocations.at,bald_reloc_records.Relocations.get,core.slice.Slice.get,
      core.slice.index.Usize.get,show rows[i]? = some x from h,bind_ok,
      core.option.Option.copied,core.option.Option.expect]
    simp
  | Compact rows =>
    refine ⟨⟨Slice.len rows,rfl,by simp [held]⟩,fun i x h => ?_⟩
    simp only [held,List.getElem?_map,Option.map_eq_some_iff] at h
    obtain ⟨y,h,rfl⟩ := h
    have run := (decodes y).choose_spec
    simp only [bald_reloc_records.Relocations.at,bald_reloc_records.Relocations.get,core.slice.Slice.get,
      core.slice.index.Usize.get,show rows[i]? = some y from h,bind_ok,core.option.Option.map,
      bald_reloc_records.Relocations.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CompactRelaRela.call_once]
    generalize (decodes y).choose = z at run ⊢
    simp [run,core.option.Option.expect]

theorem slice_exact (r : bald_reloc_records.Relocations) (first next : Std.Usize) (order : first.val ≤ next.val)
    (inside : next.val ≤ (held r).length) :
    ∃ r', bald_reloc_records.Relocations.slice (core.slice.index.SliceIndexRangeUsizeSlice bald_elf_abi.Rela)
        (core.slice.index.SliceIndexRangeUsizeSlice bald_reloc_records.CompactRela) r { start := first, «end» := next } = ok r' ∧
      held r' = ((held r).take next.val).drop first.val := by
  cases r with
  | Full rows =>
    have fits : first ≤ next ∧ next ≤ rows.length := by simp only [held] at inside; constructor <;> scalar_tac
    refine ⟨.Full (.from (rows.val.slice first.val next.val) (by have := rows.property; simp only [List.slice,List.length_take]; exact Nat.le_trans (Nat.min_le_right _ _) (by rw [List.length_drop]; omega))),?_,?_⟩
    · simp only [bald_reloc_records.Relocations.slice,bald_reloc_records.Relocations.get_range,core.slice.Slice.get,
        core.slice.index.SliceIndexRangeUsizeSlice.get,fits,and_self,ite_true,bind_ok,
        core.option.Option.map,core.option.Option.expect,P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceRelaRelocations.call_once,
        bald_reloc_records.Relocations.Full.constructor]
      simp
    · simp [held,List.slice,List.drop_take]
  | Compact rows =>
    have fits : first ≤ next ∧ next ≤ rows.length := by simp only [held,List.length_map] at inside; constructor <;> scalar_tac
    refine ⟨.Compact (.from (rows.val.slice first.val next.val) (by have := rows.property; simp only [List.slice,List.length_take]; exact Nat.le_trans (Nat.min_le_right _ _) (by rw [List.length_drop]; omega))),?_,?_⟩
    · simp only [bald_reloc_records.Relocations.slice,bald_reloc_records.Relocations.get_range,core.slice.Slice.get,
        core.slice.index.SliceIndexRangeUsizeSlice.get,fits,and_self,ite_true,bind_ok,
        core.option.Option.map,core.option.Option.expect,P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceCompactRelaRelocations.call_once,
        bald_reloc_records.Relocations.Compact.constructor]
      simp
    · simp [held,List.slice,List.drop_take]

#print axioms rows
#print axioms slice_exact
end FrameTake
