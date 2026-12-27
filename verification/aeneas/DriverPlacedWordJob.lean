import DriverAppliedWord

/-! A sufficient condition for the translated fresh copy job to
succeed. The validated image length is the returned file extent. -/
open Aeneas Aeneas.Std Result
open DriverProductionApplyTables DriverAppliedWord
namespace DriverPlacedWord

abbrev Host := SharedTypes.bald_layout_merge_types.OutputSection

variable {β : Type} [bald_output_content_validate.Foreign β]

/-- Keep the fields read by placed_job from the returned output
section. Unread fields have opaque types in this translation. -/
def exportHost (seed : Copy.Output (σ := β)) (t : Host) : Copy.Output (σ := β) :=
  {seed with
    addr := t.addr, offset := t.offset, size := t.size,
    sh_type := t.sh_type, flags := t.flags, align := t.align, «name» := t.name}

private theorem plus (v : Std.U64) : U64.checked_add v 0#u64 = some v := by
  have h := U64.checked_add_bv_spec v 0#u64
  cases e : U64.checked_add v 0#u64 with
  | none => rw [e] at h; scalar_tac
  | some x =>
    rw [e] at h
    exact congrArg some (UScalar.eq_of_val_eq (by simpa using h.2.1))

private theorem narrow (v : Std.U64) (room : v.val ≤ Std.Usize.max) :
    ∃ i : Std.Usize, core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from v =
      ok (.Ok i) ∧ i.val = v.val := by
  obtain ⟨_,run,fits,_⟩ := Straight.result
    (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec v)
  obtain ⟨x,rfl,is⟩ := fits room
  exact ⟨x,run,is⟩

private theorem extent (start limit : Std.Usize) (room : start.val + 8 ≤ limit.val) :
    ∃ e, Usize.checked_add start 8#usize = some e ∧ e ≤ limit := by
  have h := Usize.checked_add_bv_spec start 8#usize
  cases eq : Usize.checked_add start 8#usize with
  | none => rw [eq] at h; scalar_tac
  | some e =>
    rw [eq] at h
    exact ⟨e,rfl,by have := h.2.1; scalar_tac⟩

open bald_output_content_validate in
theorem copy (out : Copy.Output (σ := β)) (limit : Std.Usize) (id : Copy.Id)
    (length : 8 ≤ out.size.val) (room : out.offset.val + 8 ≤ limit.val) :
    ∃ j, placed_job id 0#u64 8#u64 out ⟨limit⟩ = ok (.Ok j) ∧
      j.section = id ∧ j.output.start.val = out.offset.val ∧
      j.output.len.val = 8 ∧ j.addr = out.addr := by
  obtain ⟨i,index,eq⟩ := narrow out.offset (by scalar_tac)
  obtain ⟨e,add,le⟩ := extent i limit (by omega)
  have eight : core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from 8#u64 =
      ok (.Ok 8#usize) := by
    obtain ⟨x,run,val⟩ := narrow 8#u64 (by scalar_tac)
    rwa [show x = 8#usize from UScalar.eq_of_val_eq (by simpa using val)] at run
  refine ⟨⟨id,⟨i,8#usize⟩,out.addr⟩,?_,rfl,eq,by simp,rfl⟩
  simp only [placed_job,bald_address_domains.FileOffset.checked_add,lift,bind_ok,
    show U64.checked_add 0#u64 8#u64 = some 8#u64 by rfl,plus,
    core.option.Option.Insts.Bald_errorInternalErrorExt.internal_context,
    core.result.Result.Insts.CoreOpsTry.branch,
    show ¬ 8#u64 > out.size by scalar_tac,ite_false,ValidatedOutput.range,
    Usize.Insts.CoreConvertTryFromFileOffsetTryFromIntError.try_from,
    index,eight,core.result.Result.map_err,bald_output_apply_types.OutputRange.within,
    add,le,ite_true]

/-- No valid copy can stand in for the source if the image stops even
one byte before the end of the eight-byte contribution. -/
theorem short {out : Copy.Output (σ := β)} {limit : Copy.Buffer} {id : Copy.Id}
    (small : limit.len.val < out.offset.val + 8) (j : Copy.Job) :
    bald_output_content_validate.placed_job id 0#u64 8#u64 out limit ≠ ok (.Ok j) := by
  intro run
  obtain ⟨_,start,len,_,fits,_⟩ := ContentPlaced.placed run
  change j.output.start.val + j.output.len.val ≤ limit.len.val at fits
  simp only [start,len] at fits
  scalar_tac

#print axioms copy
#print axioms short
end DriverPlacedWord
