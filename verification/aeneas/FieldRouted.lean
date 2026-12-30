import PlanRun
import WriteRun

/-! **Where a field leads:** to its target itself, except for a branch of ARM64 that is too far. And the offset in an output section is no larger than the address. -/
open Aeneas Aeneas.Std Result bald_pe_image_relocations
open ParseRun (tested)
open WriteRun (bound ok_inj)
namespace FieldRouted
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Programs for x64 and i386 need no thunk. -/
theorem unrouted {file : bald_parallel_write.SharedMut Std.U8} {prepared : bald_pe_write_prepare.Prepared} {at_ : bald_pe_write_types.RelocationSite} {kind : Std.U16}
    {site : Std.U64} {target : PlanRun.Target} (arm : prepared.arm64 = false) (ec : prepared.arm64ec = false) {out}
    (run : bald_pe_relocation_routing.maybe_write_range_thunk file prepared at_ kind site target = ok (.Ok out)) : out = (target.rva,PlanRun.fixed target) := by
  unfold bald_pe_relocation_routing.maybe_write_range_thunk at run
  rw [PlanRun.absolute_is] at run
  simp only [bind_ok,arm,ec,Bool.false_eq_true,ite_false] at run
  exact (core.result.Result.Ok.inj (ok_inj run)).symm

private theorem subtracted {a b : Std.U64} {o : Option Std.U64} (h : lift (U64.checked_sub a b) = ok o) : ∀ v, o = some v → v.val ≤ a.val := by
  rintro v rfl
  have := U64.checked_sub_bv_spec a b
  have h := ok_inj h
  rw [h] at this
  simp at this
  omega

private theorem left_ {T : Type} {c : Str} {o : Option T} {r} (h : core.option.Option.Insts.AnyhowContextTNever.context (core.fmt.DisplayShared Str.Insts.CoreFmtDisplay) o c = ok r) :
    ∀ v, r = .Ok v → o = some v := by
  rintro v rfl
  unfold core.option.Option.Insts.AnyhowContextTNever.context at h
  cases o with
  | some x => cases ok_inj h; rfl
  | none => cases ok_inj h

private theorem ending {target : PlanRun.Target} {prepared : bald_pe_write_prepare.Prepared} {start : Std.U64} {out1 : bald_pe_write_types.OutputSectionId} {o n}
    (run : (do
      let o4 ← lift (U64.checked_sub target.rva start)
      let r ← core.option.Option.Insts.AnyhowContextTNever.context (core.fmt.DisplayShared Str.Insts.CoreFmtDisplay) o4 (toStr "relocation target precedes its PE section")
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => do
        let i ← bald_pe_write_types.OutputSectionId.index out1
        let os ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_pe_write_plan.OutSec) prepared.outsecs i
        let number ← bald_pe_write_plan.OutSec.impl.number os
        let o5 ← core.bool.Bool.then_some (number != 0#u16) number
        ok (core.result.Result.Ok (some val,o5))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual ((Option Std.U64) × (Option Std.U16)) (core.convert.FromSame anyhow.Error) residual :
      Result (core.result.Result ((Option Std.U64) × (Option Std.U16)) anyhow.Error)) = ok (.Ok (o,n))) : ∀ v, o = some v → v.val ≤ target.rva.val := by
  obtain ⟨o4,sub,run1⟩ := bound run
  obtain ⟨r,named,run2⟩ := bound run1
  obtain ⟨cf,tried,run3⟩ := bound run2
  cases r with
  | Err e =>
    cases ok_inj tried
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run3
  | Ok w =>
    cases ok_inj tried
    obtain ⟨_,_,run4⟩ := bound run3
    obtain ⟨_,_,run5⟩ := bound run4
    obtain ⟨_,_,run6⟩ := bound run5
    obtain ⟨_,_,run7⟩ := bound run6
    cases ok_inj run7
    rintro v ⟨⟩
    exact subtracted sub _ (left_ named _ rfl)

/-- The offset of a target in its output section. -/
theorem offset_small {target : PlanRun.Target} {prepared : bald_pe_write_prepare.Prepared} {machine kind : Std.U16} {o n}
    (run : bald_pe_relocation_routing.target_section target prepared machine kind = ok (.Ok (o,n))) : ∀ v, o = some v → v.val ≤ target.rva.val := by
  unfold bald_pe_relocation_routing.target_section at run
  obtain ⟨_,_,run1⟩ := bound run
  obtain ⟨_,_,run2⟩ := bound run1
  obtain ⟨o2,_,run3⟩ := bound run2
  clear run run1 run2
  cases o2 with
  | none =>
    obtain ⟨_,_,run4⟩ := bound run3
    cases ok_inj run4
    nofun
  | some out =>
    obtain ⟨_,_,run4⟩ := bound run3
    obtain ⟨_,_,run5⟩ := bound run4
    obtain ⟨_,_,run6⟩ := bound run5
    obtain ⟨start,_,run7⟩ := bound run6
    clear run3 run4 run5 run6
    obtain ⟨_,run8⟩ | ⟨_,run8⟩ := tested run7
    · obtain ⟨b,_,run9⟩ := bound run8
      obtain ⟨_,run10⟩ | ⟨_,run10⟩ := tested run9
      · exact ending run10
      · obtain ⟨_,_,run11⟩ := bound run10
        cases ok_inj run11
        nofun
    · exact ending run8

#print axioms unrouted
#print axioms offset_small
end FieldRouted
