import HeaderStore

/-! `/DEPENDENTLOADFLAG` sets one field of the load configuration, which the image's own code supplies and may cut short. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_headers
open HeaderStore
namespace LoadFlags
set_option linter.unusedSimpArgs false

/-- The end of the field, two bytes long, in a 32-bit and a 64-bit image. -/
def reach (pe32 : Bool) : Nat := if pe32 then 0x38 else 0x50

/-- The structure is in the file up to the field and says that it has the field. -/
def Usable (file : Slice Std.U8) (at_ : Nat) (pe32 : Bool) : Prop := at_ + reach pe32 ≤ file.val.length ∧ reach pe32 ≤ num file.val at_ 4

private theorem number (file : Slice Std.U8) (at_ i : Std.Usize) (is : i.val = at_.val + 4) :
    ∃ n : Std.U32, (do
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) file {start := at_, «end» := i}
      core.option.Option.map_or write_dependent_load_flags.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8U32 o 0#u32 ()) = ok n ∧
      (at_.val + 4 ≤ file.val.length → n.val = num file.val at_.val 4) := by
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get]
  by_cases h : at_.val + 4 ≤ file.val.length
  · rw [ite_eq_left ⟨by scalar_tac,by simp only [Slice.length]; scalar_tac⟩]
    have len : (file.val.slice at_.val i.val).length = 4 := by simp [List.slice,is]; omega
    simp only [bind_ok,bind_tc_ok,core.option.Option.map_or,write_dependent_load_flags.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8U32,
      write_dependent_load_flags.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8U32.call_once]
    refine ⟨core.num.U32.from_le_bytes (.from (file.val.slice at_.val i.val) (by rw [len]; rfl)),?_,fun _ => ?_⟩
    · simp [core.array.TryFromArrayCopySlice.try_from,Slice.length,len,core.result.Result.unwrap]
    · rw [Stub.word32]; simp [num,List.slice,is]
  · rw [ite_eq_right (by simp only [Slice.length]; scalar_tac)]
    exact ⟨0#u32,by simp only [bind_ok,bind_tc_ok,core.option.Option.map_or],fun g => absurd g h⟩

/-- The range, and what storing two bytes there or giving it back unchanged does. -/
private theorem taken (file : Slice Std.U8) (k e : Std.Usize) (is : e.val = k.val + 2) (room : e.val ≤ file.val.length) :
    ∃ field back, core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) file {start := k, «end» := e} = ok (some field,back) ∧
      field.val.length = 2 ∧ (∀ s : Slice Std.U8, s.val.length = 2 → (back (some s)).val = file.val.setSlice! k.val s.val) ∧ back (some field) = file := by
  have len : (file.val.slice k.val e.val).length = 2 := by simp [List.slice,is]; omega
  refine ⟨_,_,by simp only [core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeUsizeSlice.get_mut]; rw [ite_eq_left ⟨by scalar_tac,by simp only [Slice.length]; scalar_tac⟩],
    by simpa using len,fun s two => ?_,?_⟩
  · dsimp only
    rw [dite_eq_left (by simp only [Slice.length]; omega)]
    simp
  · dsimp only
    rw [dite_eq_left (by simp only [Slice.length]; simp; omega)]
    apply Slice.ext
    simp only [Slice.from_val]
    simp only [List.setSlice!,len]
    have mid : file.val.slice k.val e.val = (file.val.drop k.val).take 2 := by simp [List.slice,is]
    rw [mid,show min 2 (file.val.length - k.val) = 2 by omega,List.take_take,Nat.min_self,List.append_assoc,← List.drop_drop,List.take_append_drop,List.take_append_drop]

/-- Without a load configuration there is a warning, and so there is if the field is not all there. Otherwise only the field changes. -/
theorem flags_exact (file : Slice Std.U8) (config : Option Std.Usize) (flags : core.num.nonzero.NonZero Std.U16 core.num.niche_types.NonZeroU16Inner) (pe32 : Bool)
    (room : ∀ a, config = some a → a.val + 0x50 ≤ Std.Usize.max) :
    ∃ w r, write_dependent_load_flags file config flags pe32 = ok (w,r) ∧
      match config with
      | none => w = some (.LoadConfig .MissingLoadConfig) ∧ r = file
      | some a => (Usable file a.val pe32 → w = none ∧ Adds a.val [(reach pe32 - 2,2,flags.inner.val.val)] file r) ∧
          (¬ Usable file a.val pe32 → w = some (.LoadConfig .NoDependentLoadFlags) ∧ r = file) := by
  have missing : dependent_load_warning (some 0#u32) pe32 = ok (some (.LoadConfig .NoDependentLoadFlags)) := by
    cases pe32 <;> simp [dependent_load_warning,core.convert.IntoFrom.into,bald_pe_warning.Warning.Insts.CoreConvertFromLoadConfig,
      bald_pe_warning.Warning.Insts.CoreConvertFromLoadConfig.from]
  cases config with
  | none =>
    refine ⟨_,_,?_,rfl,rfl⟩
    simp [write_dependent_load_flags,dependent_load_warning,core.convert.IntoFrom.into,bald_pe_warning.Warning.Insts.CoreConvertFromLoadConfig,
      bald_pe_warning.Warning.Insts.CoreConvertFromLoadConfig.from]
  | some a =>
    have room := room a rfl
    obtain ⟨i,add,wadd,iv⟩ := Straight.plusSize a 4#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at iv
    obtain ⟨n,read,means⟩ := number file a i iv
    let off : Std.Usize := if pe32 then 54#usize else 78#usize
    have ov : off.val = reach pe32 - 2 := by simp only [off,reach]; cases pe32 <;> rfl
    have high : 0x38 ≤ reach pe32 ∧ reach pe32 ≤ 0x50 := by unfold reach; split <;> omega
    have pick : (if pe32 then ok 54#usize else ok 78#usize : Result Std.Usize) = ok off := by simp only [off]; cases pe32 <;> rfl
    obtain ⟨k,ak,wk,kv⟩ := Straight.plusSize a off (by omega)
    obtain ⟨e,ae,we,ev⟩ := Straight.plusSize k 2#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨z,az,wz,zv⟩ := Straight.plusSize off 2#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at ev zv
    have wide : (UScalar.cast .Usize n : Std.Usize).val = n.val := by simp
    have value : core.num.nonzero.NonZero.get core.num.nonzero.ZeroablePrimitiveU16 flags = ok flags.inner.val := rfl
    -- The read of the size is one step for the rest.
    have body : write_dependent_load_flags file (some a) flags pe32 = (do
        let (o1,back) ← core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) file {start := k, «end» := e}
        match o1 with
        | none => ok (some (.LoadConfig .NoDependentLoadFlags),back none)
        | some field =>
          if UScalar.cast .Usize n ≥ z then do
            let field1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 field (Array.to_slice (core.num.U16.to_le_bytes flags.inner.val))
            ok (none,back (some field1))
          else ok (some (.LoadConfig .NoDependentLoadFlags),back o1)) := by
      simp only [write_dependent_load_flags,add,wadd,lift,bind_ok,bind_tc_ok,pick,ak,wk,ae,we,az,wz,missing,value]
      obtain ⟨o,ro,rn⟩ : ∃ o, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) file {start := a, «end» := i} = ok o ∧
          core.option.Option.map_or write_dependent_load_flags.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8U32 o 0#u32 () = ok n := by
        simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get] at read ⊢
        split at read <;> rename_i c
        · exact ⟨_,by rw [ite_eq_left c],by simpa only [bind_ok,bind_tc_ok] using read⟩
        · exact ⟨_,by rw [ite_eq_right c],by simpa only [bind_ok,bind_tc_ok] using read⟩
      simp only [ro,rn,bind_ok,bind_tc_ok]
      rfl
    rw [body]
    have cap : file.val.length ≤ Std.Usize.max := file.property
    by_cases inside : e.val ≤ file.val.length
    · obtain ⟨field,back,cut,two,put,same⟩ := taken file k e (by omega) inside
      have big : (UScalar.cast .Usize n ≥ z) ↔ reach pe32 ≤ n.val := by change z.val ≤ (UScalar.cast .Usize n : Std.Usize).val ↔ _; rw [wide]; omega
      have means := means (by omega)
      by_cases c : reach pe32 ≤ n.val
      · let data := Array.to_slice (core.num.U16.to_le_bytes flags.inner.val)
        have size : data.val.length = 2 := by simp [data,Array.to_slice]
        obtain ⟨x,copy,is⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 field data (by change field.val.length = data.val.length; omega))
        subst is
        refine ⟨none,back (some data),by simp only [cut,bind_ok,bind_tc_ok,uncurry]; rw [ite_eq_left (big.mpr c)]; simp only [data] at copy; simp only [copy,bind_ok,bind_tc_ok]; rfl,
          fun _ => ⟨rfl,?_⟩,fun no => absurd ⟨by omega,by omega⟩ no⟩
        have := stored file data k 2#usize a.val (reach pe32 - 2) (by omega) (by simpa using size) (by simp only [UScalar.ofNatCore_val_eq]; omega) _ (put data size)
        rwa [show Stub.unsigned data.val = flags.inner.val.val by simpa [data,Array.to_slice] using LeFields.value16 flags.inner.val] at this
      · refine ⟨_,_,by simp only [cut,bind_ok,bind_tc_ok,uncurry]; rw [ite_eq_right (fun h => c (big.mp h))],fun u => absurd (by rw [means]; exact u.2) c,fun _ => ⟨rfl,same⟩⟩
    · have cut : core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) file {start := k, «end» := e} = ok (none,fun _ => file) := by
        simp only [core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
        rw [ite_eq_right (by simp only [Slice.length]; scalar_tac)]
      refine ⟨_,_,by simp only [cut,bind_ok,bind_tc_ok,uncurry],?_,fun _ => ⟨rfl,rfl⟩⟩
      exact fun u => absurd u.1 (by omega)

#print axioms flags_exact

end LoadFlags
