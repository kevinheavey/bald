import DriverFinishInvokeCore
import DriverFinishInvokeBuild
import DriverFinishInvokeEnter
import DriverFinishInvokeSettle

/-! Derive success from the callbacks on the actual path. Each continuation
below is applied to a result proved to exist by the preceding stage. -/
namespace LinkReference.Equivalence.DriverFinishInvoke
open Aeneas Aeneas.Std Result bald_args bald_args_finish
open CommandOptions CommandSteps DriverProductionCommand Settle
set_option maxHeartbeats 1600000

variable {σ R : Type} [Foreign σ] {I : Rest (σ := σ) R} {s : State σ}
  {r : R} {strip : Bool} {paths : List String} {b : Bald σ}

def finalState (u : State σ) (dyn : bald_args_state.ElfDynamicState (σ := σ))
    (pa : bald_args_pe.PeArgs (σ := σ)) : State σ :=
  {u with elf_dynamic := dyn, pe := pa, optimization.opt_level := some u.macho.optimize}

/-- Bind the observed input list and output image to the exact calls
that supply them. Map, PE and link checks need only work on reachable data. -/
def Calls (I : Rest (σ := σ) R) (s : State σ) (r : R) (o : Outputs)
    (inputs : bald_args_state.InputState) : Prop :=
  ∃ r₁ inc r₂ d r₃,
    I.check r s = ok (.Ok (),r₁) ∧ I.incremental r₁ s = ok (inc,r₂) ∧
    SettleEffects I (patched s inc) r₂ d o inputs r₃ ∧
    ∀ id t, settle I (patched s inc) r₂ = ok (.Ok (id,d),t,r₃) →
      MapCall I t r₃ ∧
      ∀ u r₄, name_map I t r₃ = ok (u,r₄) →
      ∀ dyn, enter I u DriverFinishParse.gnu r₄ = ok ({u with elf_dynamic := dyn},r₄) →
      ∃ r₅ pa, I.pe r₄ u.pe u.common u.elf_link dyn
        {u.optimization with opt_level := some u.macho.optimize} = ok (.Ok (),r₅,pa) ∧
        BuildCalls I (finalState u dyn pa) r₅ id d

theorem run {o : Outputs} {inputs : bald_args_state.InputState}
    (c : Carries (scanned strip paths) b) (ready : CommandEnd.Ready s b)
    (mode : s.common.mode = .Gnu (.Executable false))
    (explicit : s.common.args.output_explicit = true)
    (ordinary : s.common.icf ≠ .SafeThunks)
    (valid : ∀ e, s.elf_layout.build_id ≠ .Invalid e)
    (calls : Calls I s r o inputs) :
    ∃ out last, bald_args_finish.finish I s DriverFinishParse.gnu r = ok (.Ok out,last) ∧
      out.common.output = o.image ∧ out.common.inputs = inputs.inputs ∧
      out.elf.output_kind = .Executable := by
  obtain ⟨entry,undef,known,_,fixed⟩ := defaults c ready
  obtain ⟨id,resolved⟩ := identifier fixed valid
  obtain ⟨r₁,inc,r₂,d,r₃,h₁,h₂,effects,k⟩ := calls
  have start := checked ready.simple mode h₁
  have step := patch h₂
  have same := (patchable_view step).1
  have simple : Simple (view (patched s inc)) := same.symm ▸ ready.simple
  have common : (patched s inc).common = s.common := by cases inc <;> rfl
  have target : (patched s inc).script.script_targets.val = [] := by
    cases inc <;> exact ready.targets
  obtain ⟨t,settled,image,files⟩ := settle_effects simple target
    (by rw [common,mode]) (by rw [common]; exact ordinary) (by rw [common,explicit])
    (by rw [(patchable_view step).2]; exact resolved) effects
  obtain ⟨mapCall,afterMap⟩ := k id t settled
  have past := (settle_view simple target settled).1
  rw [same] at past
  have tm : t.common.mode = .Gnu (.Executable false) := (congrArg View.mode past).trans mode
  obtain ⟨u,r₄,mapEq,output,pathsEq⟩ := mapped tm mapCall
  have kept := (congrArg View.past (name_map_view mapEq)).trans past
  have um : u.common.mode = .Gnu (.Executable false) := (congrArg View.mode kept).trans mode
  obtain ⟨dyn,entered⟩ := enter_ok (I := I) (r := r₄) um
    ((congrArg View.entry kept).trans entry)
    ((congrArg (fun v => v.dynamic.undefined.val) kept).trans undef)
    ((congrArg View.sections kept).trans ready.simple.sections)
  obtain ⟨r₅,pa,pe,buildCalls⟩ := afterMap u r₄ mapEq dyn entered
  have z : u.elf_link.z = s.elf_link.z := congrArg View.z kept
  have good : ∀ m, u.elf_link.z.packing_format ≠ .Invalid m := z.symm ▸ known
  have fragment : u.elf_layout.args.section_ordering_script = none :=
    (congrArg View.fragment kept).trans ready.simple.fragment
  obtain ⟨out,last,built,path,files',kind⟩ :=
    build_ok (s := finalState u dyn pa) um good fragment buildCalls
  refine ⟨out,last,?_,path.trans (output.trans image),
    files'.trans (congrArg (fun i => i.inputs) (pathsEq.trans files)),kind⟩
  have saw : bald_args_output_mode.OutputMode.saw_shared s.common.mode = ok false := by
    rw [mode]; rfl
  obtain ⟨flag,uses⟩ : ∃ flag, bald_args_macho.MachoArgs.uses_macho_options u.macho = ok flag := by
    unfold bald_args_macho.MachoArgs.uses_macho_options
    split <;> exact ⟨_,rfl⟩
  have resolve : bald_args_output_mode.OutputMode.resolve u.common.mode flag = ok (.Ok .Executable) :=
    by simp [um,bald_args_output_mode.OutputMode.resolve,bald_args_output_mode.Gnu.kind]
  unfold bald_args_finish.finish
  simp [start,core.result.Result.Insts.CoreOpsTry.branch,saw,step,settled,mapEq,entered,uses,resolve,pe]
  exact built

#print axioms run
end LinkReference.Equivalence.DriverFinishInvoke
