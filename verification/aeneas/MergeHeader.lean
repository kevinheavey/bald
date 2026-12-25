import MergeNamedEnds

/-! What `read_header` reads of a merge input: its bytes, the size that they are counted with, and its alignment. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_names
variable {σ : Type} [Foreign σ]

/-- What the parser checked about a section, and `is_mergeable` about its alignment. A decompressed section has the size of its contents. -/
structure Sectioned (o : bald_input_types.ObjectFile) (i : Nat) : Prop where
  header : ∃ h, o.sections.val[i]? = some h ∧ (∃ k, max h.sh_addralign.val 1 = 2^k) ∧ (h.sh_type.val = 8 ∨ h.sh_type.val = 0 ∨ h.sh_offset.val + h.sh_size.val ≤ o.data.val.length)
  opened : ∀ m, o.decompressed = some m → ∀ j : Std.U32, j.val = i → (m.1 j = none ↔ m.2 j = none) ∧ ∀ size align, m.2 j = some (size,align) →
    (∃ k, align.val = 2^k) ∧ ∀ b, m.1 j = some (.Ok b) → b.val.length ≤ size.val

theorem max_value (x y : Std.U64) : (core.cmp.impls.OrdU64.max x y).val = max x.val y.val := by
  simp only [core.cmp.impls.OrdU64.max]
  split <;> scalar_tac

/-- The bytes that the file has for a section. -/
theorem stored_ends {data : Slice Std.U8} {h : bald_elf_abi.Shdr} (inside : h.sh_type.val = 8 ∨ h.sh_type.val = 0 ∨ h.sh_offset.val + h.sh_size.val ≤ data.val.length) :
    Ends (bald_input_types.stored data h) fun b => b.val.length ≤ h.sh_size.val := by
  unfold bald_input_types.stored
  have some_type : ∃ b : Bool, (match h.sh_type with | 8#uscalar => ok true | 0#uscalar => ok true | _ => ok false : Result Bool) = ok b ∧ (b = false → h.sh_type.val ≠ 8 ∧ h.sh_type.val ≠ 0) := by
    split
    · exact ⟨true,rfl,by simp⟩
    · exact ⟨true,rfl,by simp⟩
    · rename_i a b
      exact ⟨false,rfl,fun _ => ⟨fun e => a (UScalar.eq_of_val_eq e),fun e => b (UScalar.eq_of_val_eq e)⟩⟩
  obtain ⟨b,run,no⟩ := some_type
  refine Ends.take run ?_
  cases b with
  | true =>
    refine Ends.ret ?_
    simp [Array.to_slice,Std.Array.empty]
  | false =>
    obtain ⟨n1,n2⟩ := no rfl
    have inside : h.sh_offset.val + h.sh_size.val ≤ data.val.length := by omega
    have most := data.property
    have c1 : (UScalar.cast .Usize h.sh_offset : Std.Usize).val = h.sh_offset.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have : Std.Usize.max < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
                                                           omega)
    have c2 : (UScalar.cast .Usize h.sh_size : Std.Usize).val = h.sh_size.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have : Std.Usize.max < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
                                                           omega)
    obtain ⟨z,plus,wraps,sum⟩ := Straight.plusSize (UScalar.cast .Usize h.sh_offset) (UScalar.cast .Usize h.sh_size) (by rw [c1,c2]; omega)
    refine Ends.take (m := lift _) rfl (Ends.take (m := lift _) rfl (Ends.take (x := z) (by first | exact plus | exact congrArg ok wraps) ?_))
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index]
    split
    · refine Ends.ret ?_
      simp only [Slice.from_val,List.slice]
      rw [List.length_take]
      refine (Nat.min_le_left _ _).trans ?_
      show z.val - _ ≤ _
      omega
    · rename_i bad
      exact (bad ⟨by show (UScalar.cast .Usize h.sh_offset : Std.Usize).val ≤ z.val; omega,by show z.val ≤ data.val.length; omega⟩).elim

theorem geometry_ends {o : bald_input_types.ObjectFile} {i : Std.Usize} (small : i.val < 2^32) (good : Sectioned o i.val) :
    ∃ size align, bald_input_types.ObjectFile.section_geometry o i = ok (size,align) ∧ (∃ k, align.val = 2^k) ∧
      Ends (bald_input_types.ObjectFile.section_bytes o i) fun r => ∀ b, r = .Ok b → b.val.length ≤ size.val := by
  obtain ⟨h,at_,pow,inside⟩ := good.header
  have pow : ∃ k, (core.cmp.impls.OrdU64.max h.sh_addralign 1#u64).val = 2^k := by rw [max_value]; exact pow
  obtain ⟨b,file,short⟩ := stored_ends inside
  have found : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Shdr) o.sections i = ok (some h) := by
    show ok (o.sections.val[i.val]?) = _
    rw [at_]
  have read := slice_at at_
  unfold bald_input_types.ObjectFile.section_geometry bald_input_types.ObjectFile.section_bytes
  cases dec : o.decompressed with
  | none =>
    refine ⟨h.sh_size,_,(Straight.pass read _).trans ((Straight.pass (x := core.cmp.impls.OrdU64.max h.sh_addralign 1#u64) rfl _).trans rfl),pow,Ends.take found (Ends.take file (Ends.ret fun c is => ?_))⟩
    cases is; exact short
  | some m =>
    have cast : (UScalar.cast .U32 i : Std.U32).val = i.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt small
    obtain ⟨both,open_⟩ := good.opened m dec _ cast
    cases geo : m.2 (UScalar.cast .U32 i) with
    | none =>
      have none_ := both.mpr geo
      refine ⟨h.sh_size,core.cmp.impls.OrdU64.max h.sh_addralign 1#u64,?_,pow,?_⟩
      · refine (Straight.pass (x := UScalar.cast .U32 i) rfl _).trans ((Straight.pass (x := none) (congrArg ok geo) _).trans ((Straight.pass read _).trans ((Straight.pass (x := core.cmp.impls.OrdU64.max h.sh_addralign 1#u64) rfl _).trans rfl)))
      · refine Ends.take (x := UScalar.cast .U32 i) rfl (Ends.take (x := none) (congrArg ok none_) (Ends.take found (Ends.take file (Ends.ret fun c is => ?_))))
        cases is; exact short
    | some p =>
      obtain ⟨size,align⟩ := p
      obtain ⟨pow',less⟩ := open_ size align geo
      refine ⟨size,align,(Straight.pass (x := UScalar.cast .U32 i) rfl _).trans ((Straight.pass (x := some (size,align)) (congrArg ok geo) _).trans rfl),pow',?_⟩
      cases con : m.1 (UScalar.cast .U32 i) with
      | none => rw [both.mp con] at geo; cases geo
      | some r =>
        refine Ends.take (x := UScalar.cast .U32 i) rfl (Ends.take (x := some r) (congrArg ok con) ?_)
        cases r with
        | Ok c => exact ⟨_,rfl,fun d is => by cases is; exact less c con⟩
        | Err e => exact ⟨_,rfl,fun d no => by cases no⟩

theorem read_header_ends (storage) (files : Slice bald_input_types.ObjectFile) (input : bald_input_types.InputSectionId) (naming)
    (good : ∃ o, files.val[(input.file : Std.U32).val]? = some o ∧ Sectioned o (input.section : Std.U32).val) :
    Ends (read_header storage files input naming) fun r => ∀ h, r = .Ok h → (∃ k, h.align.val = 2^k) ∧ h.data.val.length ≤ h.size.val := by
  obtain ⟨o,at_,sec⟩ := good
  have at_ : files.val[(UScalar.cast .Usize (input.file : Std.U32) : Std.Usize).val]? = some o := by rw [small_size]; exact at_
  have sec : Sectioned o (UScalar.cast .Usize (input.section : Std.U32) : Std.Usize).val := by rw [small_size]; exact sec
  have small : (UScalar.cast .Usize (input.section : Std.U32) : Std.Usize).val < 2^32 := by rw [small_size]; exact (input.section : Std.U32).hBounds
  obtain ⟨h,shdr,_⟩ := sec.header
  obtain ⟨size,align,geo,pow,r,bytes,short⟩ := geometry_ends small sec
  unfold read_header
  refine Ends.take rfl (Ends.take rfl (Ends.take (slice_at at_) (Ends.take rfl (Ends.take rfl (Ends.take (slice_at shdr) ?_)))))
  have rest (identity : Std.U32) (text : Slice Std.U8) : Ends (do
      let (size,align) ← bald_input_types.ObjectFile.section_geometry o (UScalar.cast .Usize input.section)
      let r ← bald_input_types.ObjectFile.section_bytes o (UScalar.cast .Usize input.section)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => ok (core.result.Result.Ok (⟨text,⟨h.sh_flags,h.sh_type,identity⟩,align,size,val⟩ : Header))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Header (core.convert.FromSame anyhow.Error) residual) fun r => ∀ h, r = .Ok h → (∃ k, h.align.val = 2^k) ∧ h.data.val.length ≤ h.size.val := by
    refine Ends.take geo (Ends.take bytes ?_)
    cases r with
    | Ok b => exact Ends.take rfl (Ends.ret fun x is => by cases is; exact ⟨pow,short b rfl⟩)
    | Err e => exact Ends.take rfl ⟨_,(Straight.pass (x := e) rfl _).trans rfl,fun x no => by cases no⟩
  obtain ⟨mbind,mbind_⟩ : ∃ b : Bool, (if naming.lld then ok false else do
      let i2 ← lift (h.sh_flags &&& bald_layout_mbind.FLAG)
      ok (i2 != 0#u64)) = ok b := by
    split
    · exact ⟨_,rfl⟩
    · exact ⟨_,(Straight.pass (x := h.sh_flags &&& bald_layout_mbind.FLAG) rfl _).trans rfl⟩
  refine Ends.take mbind_ ?_
  cases mbind with
  | false => exact Ends.take rfl (rest _ _)
  | true =>
    obtain ⟨flag,flag_⟩ : ∃ f, bald_elf_types.SHF_ALLOC = ok f := by unfold bald_elf_types.SHF_ALLOC; exact ⟨_,Straight.shl _ _ ⟨by decide,by decide⟩⟩
    refine Ends.take flag_ (Ends.take rfl ?_)
    by_cases loaded : (h.sh_flags &&& flag != 0#u64) = true
    · by_cases low : h.sh_info ≤ 4096#u32
      · refine Ends.take (x := true) ((ite_eq_left loaded).trans (by simp [low])) (Ends.take (x := false) rfl ?_)
        obtain ⟨z,plus,wraps,_⟩ := Straight.plus32 h.sh_info 1#u32 (by
          have : h.sh_info.val ≤ 4096 := low
          have one : (1#u32 : Std.U32).val = 1 := rfl
          scalar_tac)
        exact Ends.take (x := z) (by first | exact plus | exact congrArg ok wraps) (Ends.take rfl (Ends.take rfl (Ends.take (by
          first | exact Straight.shl _ _ ⟨by decide,by decide⟩ | rfl) (Ends.take rfl (Ends.take rfl (rest _ _))))))
      · exact Ends.take (x := false) ((ite_eq_left loaded).trans (by simp [low])) (Ends.take (x := true) rfl (Ends.take rfl (Ends.take rfl (Ends.ret fun x no => by cases no))))
    · exact Ends.take (x := false) (ite_eq_right loaded) (Ends.take (x := true) rfl (Ends.take rfl (Ends.take rfl (Ends.ret fun x no => by cases no))))

#print axioms read_header_ends
end bald_layout_bin_merge_dedup
