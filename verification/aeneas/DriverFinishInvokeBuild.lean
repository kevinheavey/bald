import CommandFinish
import DriverFinishParse

/-! The last step of finish. The two remaining Rest obligations concern
the actual ELF options and the PE value passed to out_implib. The ELF
builder itself succeeds by CommandHanded.handed. -/
namespace LinkReference.Equivalence.DriverFinishInvoke
open Aeneas Aeneas.Std Result bald_args bald_args_finish

variable {σ R : Type} [Foreign σ]
variable {I : Rest (σ := σ) R} {s : bald_args_state.ParseState (σ := σ)}
  {r : R} {id : Option bald_args_elf.BuildId} {d : Derived}

/-- The ELF records at the GNU build_elf_args call. -/
def buildStates (s : bald_args_state.ParseState (σ := σ)) (id : Option bald_args_elf.BuildId) :
    bald_args_build_elf.ElfBuildStates (σ := σ) where
  build_id := id
  lld := false
  elf_layout := s.elf_layout
  elf_link := s.elf_link
  elf_dynamic := s.elf_dynamic
  diagnostics := s.diagnostics
  script := s.script
  optimization := s.optimization

/-- Only the callbacks on the reachable arguments must return. -/
def BuildCalls (I : Rest (σ := σ) R) (s : bald_args_state.ParseState (σ := σ))
    (r : R) (id : Option bald_args_elf.BuildId) (d : Derived) : Prop :=
  ∀ elf errors,
    bald_args_build_elf.build_elf_args (buildStates s id) (.Executable,false)
      d.debug_file s.common.aux_hash
      (!s.common.information.no_standard_libraries,s.common.information.no_standard_libraries)
      s.input.link_static s.input.as_needed = ok (.Ok elf) →
    bald_args_brackets.InputGroups.lld_error s.input.groups = ok errors →
    ∃ next, I.check_link r {elf with linking := {elf.linking with
      lld_bracket_error := errors, lld_options := s.input.lld_options}} = ok (.Ok (),next) ∧
      (elf.linking.cmse_implib = true ∨ elf.linking.ld_lld = false →
        ∃ o last, I.out_implib next s.pe = ok (o,last))

private theorem brackets (groups : bald_args_brackets.InputGroups) :
    ∃ errors, bald_args_brackets.InputGroups.lld_error groups = ok errors := by
  open bald_args_brackets in
    unfold InputGroups.lld_error LldBrackets.error
    cases groups.lld.first_error with
    | none => exact ⟨_,rfl⟩
    | some e =>
      cases e <;> simp [core.option.Option.map, Error.message,
        P.Insts.CoreOpsFunctionFnOnceTupleErrorSharedStaticStr.call_once]

private theorem common (s : bald_args_state.ParseState (σ := σ))
    (mode : s.common.mode = .Gnu (.Executable false)) (d : Derived)
    (icf : bald_args_common.IcfArg) (threads : Option Usize) :
    ∃ c, bald_args_plain.finish.common_args s.common.args s.common.mode s.elf_link.z
        (s.input.inputs,s.input.lib_dirs) (s.common.args.output,d.time_trace) icf threads = ok c ∧
      c.output = s.common.args.output ∧ c.inputs = s.input.inputs := by
  obtain ⟨p,h⟩ := CommandFinish.modes (m := s.common.mode) ⟨_,mode⟩
  cases hs : s.common.args.strip_all <;>
    simp [bald_args_plain.finish.common_args,hs,p,h,CommandFinish.allowed]

private theorem completion {e : bald_args_elf.ElfArgs (σ := σ)} {p : bald_args_pe.PeArgs (σ := σ)}
    (none_ : e.layout.section_ordering_script = none)
    (calls : ∃ next, I.check_link r e = ok (.Ok (),next) ∧
      (e.linking.cmse_implib = true ∨ e.linking.ld_lld = false →
        ∃ o last, I.out_implib next p = ok (o,last))) :
    ∃ f last, complete I e p r = ok (.Ok (),f,last) ∧ f.output_kind = e.output_kind := by
  obtain ⟨next,h,k⟩ := calls
  simp [complete,none_,core.option.Option.is_some,h,core.result.Result.Insts.CoreOpsTry.branch]
  split
  · rename_i yes
    obtain ⟨o,last,got⟩ := k (.inl yes)
    simp [got]
  · split
    · simp
    · rename_i no
      obtain ⟨o,last,got⟩ := k (.inr (by simpa using no))
      simp [got]

theorem build_ok (mode : s.common.mode = .Gnu (.Executable false))
    (known : ∀ m, s.elf_link.z.packing_format ≠ .Invalid m)
    (none_ : s.elf_layout.args.section_ordering_script = none)
    (calls : BuildCalls I s r id d) :
    ∃ out last, bald_args_finish.build I s DriverFinishParse.gnu r (.Executable,false) id d = ok (.Ok out,last) ∧
      out.common.output = s.common.args.output ∧ out.common.inputs = s.input.inputs ∧
      out.elf.output_kind = .Executable := by
  obtain ⟨elf,built,hands⟩ := CommandHanded.handed (s := buildStates s id) known
    .Executable false d.debug_file s.common.aux_hash
    (!s.common.information.no_standard_libraries,s.common.information.no_standard_libraries)
    s.input.link_static s.input.as_needed
  have fragment : elf.layout.section_ordering_script = none := by
    rw [hands.layout]
    exact none_
  obtain ⟨errors,errs⟩ := brackets s.input.groups
  obtain ⟨f,last,done,kind⟩ := completion (e := {elf with linking := {elf.linking with
      lld_bracket_error := errors, lld_options := s.input.lld_options}}) (p := s.pe)
    fragment (calls elf errors built errs)
  obtain ⟨icf,hi⟩ : ∃ x, bald_args_state.IcfRequest.mode s.common.icf = ok x := by
    cases s.common.icf <;> simp [bald_args_state.IcfRequest.mode]
  obtain ⟨threads,ht⟩ : ∃ x, bald_args_threads.Threads.workers s.common.threads = ok x := by
    cases s.common.threads <;> simp [bald_args_threads.Threads.workers]
  obtain ⟨c,hc,output,inputs⟩ := common s mode d icf threads
  refine ⟨⟨s.relink_ignored_args,c,s.macho,s.pe,f⟩,last,?_,output,inputs,kind.trans hands.kind_⟩
  have lld : bald_args_output_mode.OutputMode.lld s.common.mode = ok false := by
    rw [mode]
    rfl
  unfold buildStates at built
  dsimp only at done
  have dirs : (if s.common.information.no_standard_libraries then ok false
      else if false then ok false else ok (decide (¬ false = true))) =
      ok (!s.common.information.no_standard_libraries) := by
    cases s.common.information.no_standard_libraries <;> rfl
  unfold bald_args_finish.build
  simp only [lld,bind_ok,dirs,hi,ht,std.path.PathBuf.Insts.CoreCloneClone.clone,hc,built,
    core.result.Result.Insts.CoreOpsTry.branch,errs,done]
  simp

#print axioms build_ok
end LinkReference.Equivalence.DriverFinishInvoke
