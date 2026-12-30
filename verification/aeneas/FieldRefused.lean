import PlanRun
import WriteRun

/-! **An error of the writer stays one.** Only a target that nothing defines, and the narrow fields that MinGW's startup code corrects, can still be written. -/
open Aeneas Aeneas.Std Result bald_pe_image_relocations
open ParseRun (tested)
open WriteRun (bound ok_inj)
namespace FieldRefused
variable {σ : Type} [Foreign σ] [Calls σ]

theorem defined {file : Slice Std.U8} {i} {target : PlanRun.Target} (known : PlanRun.Known target) {b out} (run : bald_pe_write_reloc.apply_unresolved file i target = ok (.Ok b,out)) :
    b = false := by
  unfold bald_pe_write_reloc.apply_unresolved at run
  obtain ⟨u,no,run1⟩ := bound run
  have : u = false := by
    obtain ⟨rva,kind⟩ := target
    cases kind with
    | Unresolved => exact absurd rfl known
    | _ => exact (ok_inj no).symm
  subst this
  cases ok_inj run1
  rfl

private theorem handed {inputs : relocations.RelocationInputs} {site : relocations.FieldSite} {error : anyhow.Error} {file : Slice Std.U8} {moves} {u out}
    (run : (do
      let s ← relocations.place inputs.objects inputs.prepared site
      let e ← anyhow.error.Error.context alloc.string.String.Insts.CoreFmtDisplay error s
      ok (core.result.Result.Err e,file,moves) : Result (core.result.Result Unit anyhow.Error × Slice Std.U8 × alloc.vec.Vec (Std.U64 × Std.U16))) = ok (.Ok u,out)) : False := by
  obtain ⟨_,_,run1⟩ := bound run
  obtain ⟨_,_,run2⟩ := bound run1
  cases ok_inj run2

private theorem residual {error : anyhow.Error} {A : Type} {x y : A} {u : Unit}
    (run : (do
      let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) (.Err error)
      ok (r,x) : Result (core.result.Result Unit anyhow.Error × A)) = ok (.Ok u,y)) : False := by
  obtain ⟨r,made,run1⟩ := bound run
  obtain ⟨_,is⟩ := WriteRun.handed made
  subst is
  cases ok_inj run1

/-- GNU ld's own check of the distance changes nothing here. -/
private theorem reached {inputs : relocations.RelocationInputs} {i : bald_pe_image_relocations.bald_pe_reloc_field.RelocInput} {site : relocations.FieldSite} {error : anyhow.Error} {file : Slice Std.U8} {moves} {u out}
    (run : (if inputs.opts.gnu then do
        let b ← relocations.writer_checks i.rtype
        if b then do
          let r1 ← relocations.reach inputs file site i.machine (i.target_rva,i.target_absolute)
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ => do
            let s ← relocations.place inputs.objects inputs.prepared site
            let e ← anyhow.error.Error.context alloc.string.String.Insts.CoreFmtDisplay error s
            ok (core.result.Result.Err e,file,moves)
          | core.ops.control_flow.ControlFlow.Break residual => do
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) residual
            ok (r2,file,moves)
        else do
          let s ← relocations.place inputs.objects inputs.prepared site
          let e ← anyhow.error.Error.context alloc.string.String.Insts.CoreFmtDisplay error s
          ok (core.result.Result.Err e,file,moves)
      else do
        let s ← relocations.place inputs.objects inputs.prepared site
        let e ← anyhow.error.Error.context alloc.string.String.Insts.CoreFmtDisplay error s
        ok (core.result.Result.Err e,file,moves) : Result (core.result.Result Unit anyhow.Error × Slice Std.U8 × alloc.vec.Vec (Std.U64 × Std.U16))) = ok (.Ok u,out)) : False := by
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · obtain ⟨b,_,run⟩ := bound run
    obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
    · obtain ⟨r1,_,run⟩ := bound run
      obtain ⟨cf,tried,run⟩ := bound run
      cases r1 with
      | Ok => cases ok_inj tried; exact handed run
      | Err => cases ok_inj tried; exact residual run
    · exact handed run
  · exact handed run

/-- **For a target that something defines** an error stays one, unless MinGW's startup code has the field in its list. -/
theorem refused_no {inputs : relocations.RelocationInputs} {file : Slice Std.U8} {i} {site : relocations.FieldSite} {target : PlanRun.Target} (known : PlanRun.Known target)
    (narrow : inputs.opts.gnu = true ∨ ∀ file at_ moves out, bald_pe_pseudo_reloc.Table.apply_narrow_address inputs.pseudo_relocs file i at_ moves ≠ ok (.Ok true,out))
    {moves} {error : anyhow.Error} {u out} : relocations.refused inputs file i site target moves error ≠ ok (.Ok u,out) := by
  intro run
  unfold relocations.refused at run
  obtain ⟨_,_,run1⟩ := bound run
  obtain ⟨_,_,run2⟩ := bound run1
  obtain ⟨_,_,run3⟩ := bound run2
  obtain ⟨_,_,run4⟩ := bound run3
  obtain ⟨⟨r,file1⟩,first,run5⟩ := bound run4
  obtain ⟨cf,tried,run6⟩ := bound run5
  clear run run1 run2 run3 run4 run5
  cases r with
  | Err => cases ok_inj tried; exact residual run6
  | Ok b =>
  cases ok_inj tried
  obtain rfl := defined known first
  replace run6 := (ite_eq_right (by simp)).symm.trans run6
  obtain ⟨_,run7⟩ | ⟨no,run7⟩ := tested run6
  · exact reached run7
  · obtain ⟨⟨r1,file2,moves1⟩,tried1,run8⟩ := bound run7
    obtain ⟨cf,tried,run9⟩ := bound run8
    cases r1 with
    | Err => cases ok_inj tried; exact residual run9
    | Ok b =>
    cases ok_inj tried
    obtain ⟨rfl,_⟩ | ⟨_,run10⟩ := tested run9
    · obtain h | h := narrow
      · exact no h
      · exact h _ _ _ _ tried1
    · exact reached run10

#print axioms refused_no
end FieldRefused
