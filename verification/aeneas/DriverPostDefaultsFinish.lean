import DriverPostDefaultsFrame
import DriverPostDefaultsBuild

/-! Follow successful finish results for arbitrary implementations of
Rest. The lower-level builder is also inhabited independently of finish. -/
namespace DriverPostDefaults
open Aeneas Aeneas.Std Result bald_args bald_args_finish CommandSteps
open DriverParsedState (State)

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {σ : Type} [Foreign σ] {s t : State σ}

private theorem transfer (h : Plain s) (same : (view t).past = (view s).past)
    (x : extra t = extra s) : Plain t := by
  have link := congrArg View.link same
  have dynamic := congrArg View.dynamic same
  simp only [extra,Prod.mk.injEq] at x
  exact ⟨(congrArg (·.no_define_common) link).trans h.noDefine,
    (congrArg (·.ld_lld) link).trans h.lld,x.1.trans h.icf,
    (congrArg (·.version_exports_section) dynamic).trans h.version,
    (congrArg View.mode same).trans h.mode,(congrArg (·.val) x.2.1).trans h.symbols,
    x.2.2.trans h.counts,(congrArg View.gc same).trans h.gc,
    (congrArg View.sections same).trans h.script⟩

theorem finished {b : CommandOptions.Bald σ} (h : Plain s)
    (ready : CommandEnd.Ready s b) {R : Type} {I : Rest (σ := σ) R} {r r' out}
    (run : finish I s gnu r = ok (.Ok out,r')) : Off ⟨out.common,out.elf⟩ := by
  have v := ready.simple
  unfold finish at run
  replace run := bound run; obtain ⟨⟨_,t1,_⟩,h1,run⟩ := run
  obtain rfl := begin_same v rfl h1
  went run
  rw [show bald_args_output_mode.OutputMode.saw_shared t1.common.mode = ok false by
    rw [h.mode]; rfl] at run
  simp only [bind_ok,Bool.false_eq_true,ite_false] at run
  replace run := bound run; obtain ⟨⟨t2,_⟩,h2,run⟩ := run
  have x2 := patchable_extra h2
  have v2 := (patchable_view h2).1
  replace run := bound run; obtain ⟨⟨q,t3,_⟩,h3,run⟩ := run
  replace run := tried run (by
    intro e; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨⟨id,named⟩,rfl,run⟩ := run
  dsimp only at run
  have ok2 : Simple (view t2) := v2.symm ▸ v
  have empty : (view t2).targets = [] := (congrArg View.targets v2).trans ready.targets
  have x3 := settle_extra ok2 empty h3
  have v3 := (settle_view ok2 empty h3).1
  replace run := bound run; obtain ⟨⟨t4,_⟩,h4,run⟩ := run
  have x4 := ((name_map_extra h4).trans x3).trans x2
  have v4 : (view t4).past = (view t1).past :=
    ((congrArg _ (name_map_view h4)).trans v3).trans (congrArg _ v2)
  have p := transfer h v4 x4
  have simple := Simple.of_past v4 v
  replace run := bound run; obtain ⟨⟨_,_⟩,h5,run⟩ := run
  obtain ⟨_,_,d,entered,rfl⟩ := enter_run simple.gnu rfl h5
  obtain ⟨_,same,_⟩ := CommandFinish.entry_added simple.gnu entered
  have ver : d.args.version_exports_section = none :=
    (congrArg (fun x => x.args.version_exports_section) same).trans p.version
  replace run := bound run; obtain ⟨macho,_,run⟩ := run
  replace run := bound run; obtain ⟨kind,resolved,run⟩ := run
  change bald_args_output_mode.OutputMode.resolve t4.common.mode macho = ok kind at resolved
  rw [p.mode] at resolved
  have eq : kind = .Ok .Executable := by
    simpa only [bald_args_output_mode.OutputMode.resolve,bald_args_output_mode.Gnu.kind,
      bind_ok,ok.injEq] using resolved.symm
  subst kind
  dsimp only at run
  replace run := bound run; obtain ⟨⟨_,_,_⟩,_,run⟩ := run
  went run
  apply built _ _ run
  · exact ⟨p.noDefine,p.lld,p.icf,ver,p.mode,p.symbols,p.counts,p.gc,p.script⟩
  · exact simple.fragment

#print axioms finished
end DriverPostDefaults
