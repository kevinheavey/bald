import ArgsParseA
import CliByteBoundary

/-! The diagnostics shared by a link follow the settings that its options change, and the alternative spellings. -/
open Aeneas Aeneas.Std Result
namespace bald_args_parse_a
open bald_args_unresolved unresolved_action
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-- If warnings were silenced exactly when the setting said so, they still are after any option. The same holds for output
that outlives an error. GNU ld starts to count fatal warnings when the first `--fatal-warnings` takes effect. -/
theorem effects_exact (policy policy' : DiagnosticPolicy) (fatal fatal' quiet' : Bool) (context : Context) (flag : Str)
    (effects : Effects)
    (run : settle policy fatal context.silenced context flag = ok (some effects,policy',fatal',quiet')) :
    quiet' = (context.silenced || effects.silence) ∧
      policy'.keep_output = (policy.keep_output || effects.retain_output) ∧
      effects.begin_fatal = (!context.lld && !fatal && fatal') := by
  obtain ⟨lld,ld64,silenced,errors⟩ := context
  obtain ⟨severity,keep⟩ := policy
  by_cases w0 : flag = toStr "--warn-unresolved-symbols"
  · subst w0
    cases lld <;> cases ld64 <;> cases errors <;> cases silenced <;>
      simp [settle,CliNumeric.identical,Effects.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
        DiagnosticPolicy.retain_output] at run <;>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := run <;> simp
  by_cases w1 : flag = toStr "--error-unresolved-symbols"
  · subst w1
    cases lld <;> cases ld64 <;> cases errors <;> cases silenced <;>
      simp [settle,CliNumeric.identical,Effects.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
        DiagnosticPolicy.retain_output] at run <;>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := run <;> simp
  by_cases w2 : flag = toStr "--noinhibit-exec"
  · subst w2
    cases lld <;> cases ld64 <;> cases errors <;> cases silenced <;>
      simp [settle,CliNumeric.identical,Effects.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
        DiagnosticPolicy.retain_output] at run <;>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := run <;> simp
  by_cases w3 : flag = toStr "--noinhibit_exec"
  · subst w3
    cases lld <;> cases ld64 <;> cases errors <;> cases silenced <;>
      simp [settle,CliNumeric.identical,Effects.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
        DiagnosticPolicy.retain_output] at run <;>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := run <;> simp
  by_cases w4 : flag = toStr "-w"
  · subst w4
    cases lld <;> cases ld64 <;> cases errors <;> cases silenced <;>
      simp [settle,CliNumeric.identical,Effects.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
        DiagnosticPolicy.retain_output] at run <;>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := run <;> simp
  by_cases w5 : flag = toStr "--no-warnings"
  · subst w5
    cases lld <;> cases ld64 <;> cases errors <;> cases silenced <;>
      simp [settle,CliNumeric.identical,Effects.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
        DiagnosticPolicy.retain_output] at run <;>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := run <;> simp
  by_cases w6 : flag = toStr "--fatal-warnings"
  · subst w6
    cases lld <;> cases ld64 <;> cases errors <;> cases silenced <;>
      simp [settle,CliNumeric.identical,Effects.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
        DiagnosticPolicy.retain_output] at run <;>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := run <;> simp
  by_cases w7 : flag = toStr "--no-fatal-warnings"
  · subst w7
    cases lld <;> cases ld64 <;> cases errors <;> cases silenced <;>
      simp [settle,CliNumeric.identical,Effects.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
        DiagnosticPolicy.retain_output] at run <;>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := run <;> simp
  simp [settle,w0,w1,w2,w3,w4,w5,w6,w7,Effects.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default] at run

theorem spellings (policy : DiagnosticPolicy) (fatal quiet : Bool) (context : Context) :
    settle policy fatal quiet context (toStr "--no-warnings") = settle policy fatal quiet context (toStr "-w") ∧
    settle policy fatal quiet context (toStr "--noinhibit_exec") =
      if context.lld then ok (none,policy,fatal,quiet) else settle policy fatal quiet context (toStr "--noinhibit-exec") := by
  obtain ⟨lld,ld64,silenced,errors⟩ := context
  constructor
  · simp [settle,CliNumeric.identical]
  · cases lld <;> simp [settle,CliNumeric.identical,Effects.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default]

#print axioms effects_exact
#print axioms spellings
end bald_args_parse_a
