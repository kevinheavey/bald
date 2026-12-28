import DriverFinishParseCommand

/-! Data used by the translated finishing calls on the direct executable path. -/
namespace LinkReference.Equivalence.DriverFinishInvoke
open Aeneas Aeneas.Std Result bald_args bald_args_finish
open CommandOptions CommandSteps DriverProductionCommand

variable {σ R : Type} [Foreign σ] {I : Rest (σ := σ) R}
    {s : bald_args_state.ParseState (σ := σ)} {r next : R}
    {strip : Bool} {paths : List String} {b : Bald σ}

theorem defaults (c : Carries (scanned strip paths) b) (h : CommandEnd.Ready s b) :
    s.common.args.entry = .DriverDefault ∧ s.elf_dynamic.args.undefined.val = [] ∧
    (∀ m, s.elf_link.z.packing_format ≠ .Invalid m) ∧
    b.common.icf ≠ .SafeThunks ∧ s.elf_layout.build_id ≠ .Random := by
  rw [h.entry,h.undefined,h.z,h.build]
  refine ⟨c.entry,?_,c.elf.2.2,?_,?_⟩
  · have forced : List.Forall₂ CommandOptions.Symbol b.dynamic.args.undefined.val [] := c.forced
    exact List.eq_nil_of_length_eq_zero forced.length_eq
  · have icf : none = folding b.common.icf := congrArg LinkFinish.Options.icf c.finish
    intro bad
    rw [bad] at icf
    contradiction
  · have id : none = identity b.layout.build_id := congrArg LinkFinish.Options.buildId c.finish
    intro bad
    rw [bad] at id
    contradiction

theorem identifier {sel : bald_args_build_id.Selection} (fixed : sel ≠ .Random)
    (valid : ∀ e, sel ≠ .Invalid e) :
    ∃ id, bald_args_build_id.Selection.resolve sel = ok (.Ok id) := by
  cases sel <;> first | exact ⟨_,rfl⟩ | contradiction | exact False.elim (valid _ rfl)

theorem checked {q : core.result.Result Unit anyhow.Error}
    (v : Simple (view s)) (mode : s.common.mode = .Gnu (.Executable false))
    (check : I.check r s = ok (q,next)) :
    bald_args_finish.begin I s DriverFinishParse.gnu r = ok (q,s,next) := by
  have thumb : s.common.args.thumb_entry = none := v.thumb
  cases q <;> simp [bald_args_finish.begin,bald_args_finish.thumb,thumb,core.option.Option.is_some,
    formats,core.result.Result.Insts.CoreOpsTry.branch,check,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    mode,bald_args_output_mode.OutputMode.lld]

def patched (s : bald_args_state.ParseState (σ := σ)) (inc : Option Bool) :=
  match inc with
  | none => s
  | some on => {s with elf_link.args.incremental := on}

theorem patch {inc : Option Bool} (call : I.incremental r s = ok (inc,next)) :
    patchable I s r = ok (patched s inc,next) := by
  cases inc <;> simp [patchable,call,patched]

def MapCall (I : Rest (σ := σ) R) (s : bald_args_state.ParseState (σ := σ)) (r : R) : Prop :=
  s.macho.ld64_syntax = false → ∀ path, s.common.args.map_file = some path →
    ∃ p next, I.map_file r path s.common.args.output = ok (p,next)

theorem mapped (mode : s.common.mode = .Gnu (.Executable false)) (h : MapCall I s r) :
    ∃ t last, name_map I s r = ok (t,last) ∧
      t.common.args.output = s.common.args.output ∧ t.input = s.input := by
  unfold name_map
  rw [mode]
  have lld : bald_args_output_mode.OutputMode.lld (.Gnu (.Executable false)) = ok false := rfl
  simp only [lld,bind_ok,Bool.false_eq_true,ite_false]
  cases ld : s.macho.ld64_syntax
  · cases file : s.common.args.map_file with
    | none => exact ⟨_,_,rfl,rfl,rfl⟩
    | some path =>
      obtain ⟨p,next,call⟩ := h ld path file
      simp [core.option.Option.take,std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,call]
  · exact ⟨_,_,rfl,rfl,rfl⟩

#print axioms defaults
#print axioms identifier
#print axioms checked
#print axioms patch
#print axioms mapped
end LinkReference.Equivalence.DriverFinishInvoke
