import DriverFinishInvokeSettleCalls

/-! Success of the translated `settle` for the direct GNU executable.
Track Rest through every call and recover the actual paths and image. -/
namespace LinkReference.Equivalence.DriverFinishInvoke
open Aeneas Aeneas.Std Result bald_args bald_args_finish CommandSteps
open Settle
variable {σ R : Type} [Foreign σ] {s : State σ} {I : Rest (σ := σ) R} {r r' : R}
  {id : Option bald_args_elf.BuildId} {d : Derived} {o : Outputs}
  {inputs : bald_args_state.InputState}

namespace Settle

def named (s : State σ) (o : Outputs) : State σ :=
  { s with
    common.args.output := o.image
    common.args.dependency_file := o.dependencies
    common.args.reproduce := o.reproduce
    common.args.map_file := o.map
    common.time_trace := .Disabled
    elf_link.args.gc_report := o.gc_report
    diagnostics.separate_debug_file := .Disabled }

theorem names_ok (h : I.outputs r (names s) s.common.args.chroot s.common.repro s.common.time_trace
      s.diagnostics.separate_debug_file = ok ((o,d),r')) :
    name_outputs I s r = ok (d,named s o,r') := by
  have copy : core.option.CloneOption.clone std.path.PathBuf.Insts.CoreCloneClone
      s.common.args.chroot = ok s.common.args.chroot := by
    cases s.common.args.chroot <;>
      simp [core.option.CloneOption.clone,std.path.PathBuf.Insts.CoreCloneClone.clone]
  unfold names at h
  simp [name_outputs,core.mem.take,bald_args_common.side_output.SideOutput.Insts.CoreDefaultDefault.default,
    bald_args_common.side_output.Destination.Insts.CoreDefaultDefault.default,
    std.path.PathBuf.Insts.CoreDefaultDefault.default,bald_args_common.GcReport.Insts.CoreDefaultDefault.default,
    core.option.Option.take,copy,h,named]

theorem scripted_ok (v : Simple (view s)) : scripted s false = ok false := by
  have h1 : s.script.script_sections = none := v.sections
  have h2 : s.elf_dynamic.defsym_exprs.val = [] := v.exprs
  have h3 : s.elf_dynamic.args.defsym_aliases.val = [] := v.aliases
  have h4 : s.elf_dynamic.defsym_order.val = [] := v.ordered
  simp [scripted,h1,empty_run,h2,h3,h4]

theorem ignored_ok (sel : bald_args_build_id.Selection) :
    (match sel with
    | .Disabled => ok false
    | .Selected _ => ok false
    | .Random => ok false
    | .IgnoredStyle => ok true
    | .Invalid _ => ok false) = ok (ignored sel) := by cases sel <;> rfl

private theorem proceed : core.result.Result.Insts.CoreOpsTry.branch
    (.Ok () : core.result.Result Unit anyhow.Error) = ok (.Continue ()) := rfl

private theorem advance {A B : Type} {x : Result A} {a : A} {f : A → Result B} {b : B}
    (h : x = ok a) (next : f a = ok b) : (x >>= f) = ok b := by
  rw [h,bind_tc_ok,next]

end Settle

set_option maxHeartbeats 2200000 in
theorem settle_effects (simple : Simple (view s)) (targets : s.script.script_targets.val = [])
    (mode : s.common.mode = .Gnu (.Executable false)) (ordinary : s.common.icf ≠ .SafeThunks)
    (output : s.common.args.output_explicit = true)
    (identifier : bald_args_build_id.Selection.resolve s.elf_layout.build_id = ok (.Ok id))
    (calls : SettleEffects I s r d o inputs r') :
    ∃ t, settle I s r = ok (.Ok (id,d),t,r') ∧ t.common.args.output = o.image ∧ t.input = inputs := by
  obtain ⟨r₁,r₂,order,r₃,z,warnings,tag,pos,r₄,hwords,hdefs,hwarn,hpos,
    r₅,r₆,u,r₇,r₈,r₉,hpages,hbundle,hversions,hinputs,hpaths,houtput⟩ := calls
  let a := {words s with elf_layout.build_id := .Disabled}
  let b := {a with
    elf_dynamic.cli_script_order := order, elf_dynamic.defsyms_before_script := none,
    script.defsyms_only := false}
  let c := {b with elf_link.ignored_z := z, script.warnings := warnings, optimization.args.memtag := tag}
  let p := pages s order z warnings tag pos
  have startup : a.script.startup_file = none := simple.startup
  have power : a.common.generic_ppc = false := simple.power
  have metal : a.optimization.args.arm.bare_metal = false := simple.metal
  have explicit : a.common.args.output_explicit = true := output
  have sections : c.script.script_sections = none := simple.sections
  have hstart : start I a r₁ = ok (a,r₁) := by simp [start,startup,core.option.Option.is_some]
  have himage : name_image a = ok a := by simp [name_image,explicit]
  have hpower : power_base a false false = ok a := by simp [power_base,power]
  have hmetal : bare_metal I a false false r₁ = ok (a,r₁) := by simp [bare_metal,metal]
  have hdefine : define I a false r₁ = ok (.Ok (),b,r₂) := by
    unfold define
    rw [scripted_ok (s := a) simple]
    simp [a,words,hdefs,b]
  have harrange : arrange I c false r₃ = ok (.Ok (),p,r₄) := by
    unfold arrange
    have absent : core.option.Option.is_some c.script.script_sections = false := by rw [sections]; rfl
    simp only [absent,Bool.false_eq_true,ite_false]
    exact advance hpos rfl
  have hfmt := format_ok (s := p) simple targets I r₅
  have v : Simple (view (bundle p)) := Simple.of_past (target_view (target_ok p)) simple
  have icf : (bundle p).common.icf ≠ .SafeThunks := by
    unfold bundle
    split <;> exact ordinary
  obtain ⟨hframe,hsafe,_⟩ := frame_ok v icf r₅ I
  have hentry := (frame_ok v icf r₆ I).2.2
  have hnames : name_outputs I {u with input := inputs} r₉ =
      ok (d,named {u with input := inputs} o,r') := names_ok houtput
  have rel : bald_args_output_mode.OutputMode.relocatable s.common.mode = ok false := by
    simp [mode,bald_args_output_mode.OutputMode.relocatable,bald_args_output_mode.OutputMode.requests,
      bald_args_output_mode.Gnu.kind,bald_args_elf.OutputKind.is_shared,bald_args_elf.OutputKind.is_pie,
      bald_args_elf.OutputKind.is_relocatable]
  refine ⟨named {u with input := inputs} o, ?_, rfl,rfl⟩
  unfold settle
  refine advance (modes (m := s.common.mode) simple.gnu) ?_
  refine advance rel ?_
  simp only [core.mem.take,alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    bald_args_build_id.Selection.Insts.CoreDefaultDefault.default,bind_ok]
  refine advance hwords ?_
  refine advance proceed ?_
  refine advance (ignored_ok s.elf_layout.build_id) ?_
  refine advance identifier ?_
  refine advance hstart ?_
  refine advance himage ?_
  refine advance hpower ?_
  refine advance hmetal ?_
  refine advance hdefine ?_
  refine advance proceed ?_
  refine advance hwarn ?_
  refine advance proceed ?_
  refine advance harrange ?_
  refine advance proceed ?_
  refine advance hpages ?_
  refine advance proceed ?_
  refine advance hfmt ?_
  refine advance proceed ?_
  refine advance (show static_inputs I (bundle p) false r₅ = ok (bundle p,r₅) from rfl) ?_
  refine advance hframe ?_
  refine advance hsafe ?_
  refine advance proceed ?_
  refine advance hbundle ?_
  refine advance proceed ?_
  refine advance hentry ?_
  refine advance (versions_ok hversions) ?_
  refine advance proceed ?_
  refine advance hinputs ?_
  refine advance proceed ?_
  refine advance hpaths ?_
  exact advance hnames rfl

theorem settle_ok (simple : Simple (view s)) (targets : s.script.script_targets.val = [])
    (mode : s.common.mode = .Gnu (.Executable false)) (ordinary : s.common.icf ≠ .SafeThunks)
    (output : s.common.args.output_explicit = true)
    (identifier : bald_args_build_id.Selection.resolve s.elf_layout.build_id = ok (.Ok id))
    (calls : SettleCalls I s r) :
    ∃ d t r', settle I s r = ok (.Ok (id,d),t,r') := by
  obtain ⟨d,o,inputs,r',effects⟩ := calls
  obtain ⟨t,h,_⟩ := settle_effects simple targets mode ordinary output identifier effects
  exact ⟨d,t,r',h⟩

#print axioms settle_effects
#print axioms settle_ok

end LinkReference.Equivalence.DriverFinishInvoke
