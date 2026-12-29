import DriverIntakeBothArgs
import DriverIntakeBothRun

/-! Recover the exact common fields used by the projected intake. The
ZOptions guard matters even when the plain parser never saw -s. -/
namespace LinkReference.Equivalence.DriverIntakeBoth.Args
open Aeneas Aeneas.Std Result bald_args
open bald_args_common (CommonArgs)
open bald_args_plain.finish (common_args)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable (a : CommonArgs) (z : bald_args_state.ZOptions)
  (inputs : alloc.vec.Vec bald_args_common.Input × alloc.vec.Vec std.path.PathBuf)
  (names : std.path.PathBuf × Option std.path.PathBuf) (threads : Option Std.Usize)

/-- For all input vectors. Preserve the output operand, both flags
and the input vector across the actual final constructor. -/
theorem common :
    ∃ c, common_args a (.Gnu (.Executable false)) z inputs names .None threads = ok c ∧
      c.inputs = inputs.1 ∧ c.output = a.output ∧ c.output_name = names.1 ∧
      c.relocatable = false ∧ c.shared = false ∧ c.icf = .None ∧
      c.strip_all = (a.strip_all || z.no_section_headers) ∧ c.strip_debug = a.strip_debug := by
  have allow (m : bald_args_common.MultipleDefinitions) :
      bald_args_common.MultipleDefinitions.allowed m = ok !(m matches .Reject) := by
    cases m <;> simp [bald_args_common.MultipleDefinitions.allowed,
      core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
      bald_args_common.MultipleDefinitions.Insts.CoreCmpPartialEqMultipleDefinitions.eq,
      Discriminant.read_discriminant,bald_args_common.MultipleDefinitions.read_discriminant]
  cases inputs
  cases names
  cases h : a.strip_all <;>
    simp [common_args,h,allow,bald_args_output_mode.OutputMode.relocatable,
      bald_args_output_mode.OutputMode.shared,bald_args_output_mode.OutputMode.requests,
      bald_args_output_mode.Gnu.kind,bald_args_elf.OutputKind.is_shared,
      bald_args_elf.OutputKind.is_relocatable,bald_args_elf.OutputKind.is_pie]

theorem headerOverride (off : a.strip_all = false) (headers : z.no_section_headers = true) :
    ∃ c, common_args a (.Gnu (.Executable false)) z inputs names .None threads = ok c ∧
      c.strip_all = true ∧ c.strip_debug = a.strip_debug := by
  obtain ⟨c,run,_,_,_,_,_,_,all,debug⟩ := common a z inputs names threads
  exact ⟨c,run,by rw [all,off,headers]; rfl,debug⟩

/- The remaining words set the stack policy, output and operands.
We project their common fields and require that those handlers and
settlement preserve the two bits of the translated prefix. -/
variable {σ : Type} [bald_args.Foreign σ] (b : Bool) (initial : CommandOptions.Bald σ)
  (first : bald_args_state.CommonState.Insts.CoreDefaultDefault.default = ok initial.common)
  (ld64 : initial.macho.ld64_syntax = false) (out : initial.macho.output_option = none)
  (saved : (a.strip_all,a.strip_debug) =
    ((afterStrip b initial).common.args.strip_all,(afterStrip b initial).common.args.strip_debug))
  (headers : z.no_section_headers = false)

include first ld64 out saved headers in
theorem projected :
    ∃ c, common_args a (.Gnu (.Executable false)) z inputs names .None threads = ok c ∧
      c.inputs = inputs.1 ∧ c.output = a.output ∧ c.relocatable = false ∧ c.icf = .None ∧
      c.strip_all = stripAll (settings b) ∧ c.strip_debug = stripDebug (settings b) ∧
      policies c.strip_debug c.strip_all false = some (b,false,false) ∧
      prepSites c.strip_debug c.strip_all =
        DriverDriveSites.Flow.emit (if b then 12 else 14) (.emit 22 (.emit 23 .ret)) := by
  obtain ⟨_,_,_,_,all,debug⟩ := prefixSteps b initial first ld64 out
  obtain ⟨c,run,files,path,_,rel,_,icf,on,dbg⟩ := common a z inputs names threads
  have one : c.strip_all = stripAll (settings b) := by
    rw [on,headers,Bool.or_false,(Prod.mk.inj saved).1,all,(flags b).2.1]
  have two : c.strip_debug = stripDebug (settings b) := by
    rw [dbg,(Prod.mk.inj saved).2,debug,(flags b).2.2.1]
  refine ⟨c,run,files,path,rel,icf,one,two,?_,?_⟩
  · rw [one,two,parsePolicy,Bool.and_false]
  · rw [one,two,(flags b).2.1,(flags b).2.2.1,preFlow]

open DriverProductionRoot DriverProductionObserve
open DriverColdIntake (Operands Sites)
open DriverPositiveExample

/- Obtain the actual constructor output, setup return and driver
handoff for the same command. The preceding projection includes the
typed File inputs and output bytes. -/
include first ld64 out saved headers in
theorem atCaller {τ G X H ε R D L Stage ρ : Type} [bald_input_materialize.Foreign τ]
    [bald_input_materialize.Calls τ] {i : BaldStage.Inner} {src : Bald.Source τ}
    [bald_input_parse.Foreign ρ] [bald_input_parse.Calls ρ]
    (o : Operands τ G X H) (r : Sites i τ ε G R D L)
    (io : IOArgs ε H X Stage) (s : DriverDriveSites.Aux ε G)
    (resolve : String → String) (display : ε → String) (unsupported : ε)
    (tailCalls : LinkRoutes.Calls (Bald.Types i τ))
    (layouts : bald_input_parse.Layouts ρ) (wide : System.Platform.numBits = 64)
    (h : Prefix o r b ρ src)
    (path : a.output = (CommandWords.str (command b).output).val)
    (files : inputs.1.val.map (·.kind) =
      paths.map (fun nm => bald_args_common.InputKind.File (.Borrowed (CommandWords.str nm)))) :
    let j := caller o r b io s resolve display unsupported
    ∃ c g p, common_args a (.Gnu (.Executable false)) z inputs names .None threads = ok c ∧
      c.output = (CommandWords.str "out").val ∧
      c.inputs.val.map (·.kind) =
        paths.map (fun nm => bald_args_common.InputKind.File (.Borrowed (CommandWords.str nm))) ∧
      c.strip_all = stripAll (r.settings g) ∧ c.strip_debug = stripDebug (r.settings g) ∧
      (c.strip_all,c.strip_debug) = (b,false) ∧
      prepare io o.frame.output_transaction o.estimate (r.settings g)
        ((PC.files.read "out").map ByteArray.size) = some (c.strip_all,.ok none) ∧
      Entry j PC.files (words b) g p ∧ p.fileIndices = [0,1] ∧
      j.run PC.files (words b) = r.finish p := by
  intro j
  obtain ⟨c,run,ins,dest,_,_,all,debug,_⟩ :=
    projected a z inputs names threads b initial first ld64 out saved headers
  obtain ⟨_,_,absent,g,p,_,_,entry,cfg,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ids,_,_,_,_,ret⟩ :=
    reached o r b io s resolve display unsupported tailCalls layouts wide h
  have output : (command b).output = "out" := by cases b <;> rfl
  refine ⟨c,g,p,run,?_,?_,?_,?_,?_,?_,entry,ids,ret⟩
  · rw [dest,path,output]
  · rw [ins,files]
  · rw [cfg,all]
  · rw [cfg,debug]
  · rw [all,debug,(flags b).2.1,(flags b).2.2.1]
  · rw [cfg,absent,Option.map_none,missing,all,(flags b).2.1]

#print axioms common
#print axioms headerOverride
#print axioms projected
#print axioms atCaller
end LinkReference.Equivalence.DriverIntakeBoth.Args
