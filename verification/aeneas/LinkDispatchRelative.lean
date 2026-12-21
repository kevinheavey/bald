import LinkDispatchAux
import LinkDispatchResult

open Aeneas Aeneas.Std Result bald_output_apply_util
open LinkLayout LinkRepair.Extracted LinkReference.Fresh
open Direct Direct.bald_input_types
namespace LinkReference.Dispatch
set_option maxRecDepth 16384
set_option maxHeartbeats 9000000
set_option linter.concreteInstances false
variable [Direct.Calls]

theorem pc32Body (i : ApplyInput) (s : Buffer) (a base off : Std.U64)
    (value : i.symbol = UScalar.hcast .I64 a)
    (place : i.place = UScalar.hcast .I64 (core.num.U64.wrapping_add base off))
    (present : FilePresent i) (nodyn : i.layout.dynamic = none)
    (shared : i.layout.shared = false) (static : i.shared_dyn = none)
    (branches : i.branch_routes = none) :
    basic.apply false s i .PcRelative32 =
      respond s .range (relative32 s i.off a i.addend base off) := by
  have fallback := noPlt i present nodyn
  obtain ⟨row, get⟩ := present
  have file :
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Slice GlobalId))
        i.resolution.file_globals (UScalar.cast .Usize i.job.section.file) = ok row := by
    simp at get
    simp [alloc.vec.Vec.index_usize,get]
  obtain ⟨r,checked,_⟩ := returns (Fresh.relative a i.addend base off)
  simp only [basic.apply, shared, Bool.false_eq_true, ↓reduceIte, fallback,
    core.option.Option.unwrap_or, ite_self, bind_ok, InputSectionId.impl.file, FileId.impl.index,
    file, static, noPreemption, branches, value, place, relative32, checked]
  cases r with
  | Ok _ => simp [respond32]
  | Err _ => simp [rangeError,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,respond,reply]

end LinkReference.Dispatch
