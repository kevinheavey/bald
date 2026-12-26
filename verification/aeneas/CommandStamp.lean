import InputCacheWriter

/-! Relinks after a small edit reuse a cache only for the command that wrote it. The cache holds one hash for that:
the full hash of the arguments, when it equals their hash without the edited inputs. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_input_cache_format
set_option linter.unusedSimpArgs false

abbrev Hash := core.num.nonzero.NonZero Std.U64 core.num.niche_types.NonZeroU64Inner

/-- The stored hash certifies the recorded command only when that command's hash is both hashes of this link. -/
theorem stamp_belongs_to_recorded_command (full churn : Std.U64) (recorded : Option Hash) :
    (do let stamp ← _root_.bald_input_cache_writer.bald_input_cache_format.recorded.StrictChurn.from_hashes full churn
        _root_.bald_input_cache_writer.bald_input_cache_format.recorded.StrictChurn.for_command stamp recorded) =
      ok (recorded.filter fun hash => decide (hash.inner.val = full ∧ hash.inner.val = churn)) := by
  have value (h : Hash) (c : Std.U64) :
      _root_.bald_input_cache_writer.bald_input_cache_format.recorded.StrictChurn.from_hashes.closure.Insts.CoreOpsFunctionFnOnceTupleShared1NonZeroU64NonZeroU64InnerBool.call_once c h =
        ok (decide (h.inner.val = c)) := by
    simp [_root_.bald_input_cache_writer.bald_input_cache_format.recorded.StrictChurn.from_hashes.closure.Insts.CoreOpsFunctionFnOnceTupleShared1NonZeroU64NonZeroU64InnerBool.call_once]
  have equal (h : Hash) (c : Option Hash) :
      _root_.bald_input_cache_writer.bald_input_cache_format.recorded.StrictChurn.for_command.closure.Insts.CoreOpsFunctionFnOnceTupleShared1NonZeroU64NonZeroU64InnerBool.call_once c h =
        ok (decide (c.map (fun x => x.inner.val) = some h.inner.val)) := by
    rcases c with _ | ⟨⟨c,nc⟩⟩ <;> rcases h with ⟨⟨h,nh⟩⟩ <;>
      simp [_root_.bald_input_cache_writer.bald_input_cache_format.recorded.StrictChurn.for_command.closure.Insts.CoreOpsFunctionFnOnceTupleShared1NonZeroU64NonZeroU64InnerBool.call_once,
        core.option.PartialEqOption.eq,bald_input_cache_writer.core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq,eq_comm]
  simp only [_root_.bald_input_cache_writer.bald_input_cache_format.recorded.StrictChurn.from_hashes,
      _root_.bald_input_cache_writer.bald_input_cache_format.recorded.StrictChurn.for_command,core.option.Option.filter,value,equal,
      core.num.nonzero.NonZero.new,bind_ok]
  by_cases zero : full.val = 0
  · rcases recorded with _ | ⟨⟨hash,nonzero⟩⟩
    · simp [zero]
    · have : hash ≠ full := fun h => nonzero (h ▸ zero)
      simp [zero,this,Option.filter]
  · by_cases same : full = churn
    · subst same
      rcases recorded with _ | ⟨⟨hash,nonzero⟩⟩
      · simp [zero]
      · by_cases is : hash = full
        · subst is; simp [zero,Option.filter]
        · simp [zero,is,Ne.symm is,Option.filter]
    · rcases recorded with _ | ⟨⟨hash,nonzero⟩⟩
      · simp [zero,same]
      · have : ¬(hash = full ∧ hash = churn) := fun h => same (h.1 ▸ h.2)
        simp [zero,same,this,Option.filter]

#print axioms stamp_belongs_to_recorded_command
end bald_input_cache_format
