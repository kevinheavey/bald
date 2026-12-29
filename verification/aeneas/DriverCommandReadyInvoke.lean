import DriverCommandReadyFinish
import DriverCommandReadyTail
import DriverFinishInvokeRun
import DriverFinishInvokeFrame

/-! Eliminate the successful finish premise using calls on the reachable
GNU path. As in handoff, the parser return and the call from the outer
driver to finish_parse are fragment boundaries, not execution claims. -/
namespace LinkReference.Equivalence.DriverCommandReady
open Aeneas Aeneas.Std Result bald_args
open DriverGnuDomain DriverProductionCommand DriverFinishParse
open DriverCommandReadyFront (FrontCalls frontWith)
open DriverOptionsFinish (PS Roots)
open DriverAfterOptions (before)
open BaldStageCommand (First parts settings)
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

variable {σ ε D H J : Type} [Foreign σ] {disk : CoreLink.Files}
  {strip : Bool} {paths : List String} {line : Slice Str}
  (front : FrontCalls σ) (roots : Roots) (error : PS σ → Bool → Bool → Str → ε)

/-- Select the witnesses before specifying any callbacks. The actual
PE and deferred observations are needed only on the initial defaults.
Reachability ends at bb277, the search_dirs boundary. -/
theorem invoke (d : CommandClaim.Driver σ) (domain : Domain disk (argv strip paths))
    (texts : List.Forall₂ CommandWords.Text line.val (argv strip paths))
    (I : bald_args_finish.Rest (σ := σ) (Steps D H J))
    (obs : DriverPreFinish.Observe σ)
    (defs : DriverReadyTail.Defaults obs (DriverFirstState.leaves d.first))
    (trace : Unit → Result Bool)
    (binding : bald_args_elf.DynamicArgs (σ := σ) → Result (bald_args_elf.DynamicArgs (σ := σ)))
    (diag : D) (hints : H) (slot : Option (Option J)) (banner : Option String) :
    ∃ b n t, CommandClaim.Took d disk (argv strip paths) b [] ∧
      bald_args_plain.words.start d.first (before σ) line = ok (n,t) ∧
      n.val = line.val.length ∧ frontWith front t = some ([],.ok t) ∧
      ∀ flag, let final := finalState t flag
        DriverAfterOptions.linked (reply t flag) 0 = ok (.call (reply t flag) false true) ∧
        DriverOptionsFinish.finishOptions roots error (reply t flag) false true = ok (.Ok (),final) ∧
        CommandEnd.Ready final b ∧
        CommandAsked.read d disk (argv strip paths) = some (CommandAsked.asked (parts final)) ∧
        settings (parts final) (argv strip paths) = projected strip paths ∧
        (∀ (env : DriverPreFinish.Env) u, DriverPreFinish.Reaches obs final env u ↔
          (env = none ∨ env = some [48] ∨ env = some [49]) ∧ u = final) ∧
        ∀ o inputs, DriverFinishInvoke.Calls I final ⟨diag,.Gnu,hints,slot⟩ o inputs →
        ∃ out last,
          bald_args_finish.finish I final gnu ⟨diag,.Gnu,hints,slot⟩ = ok (.Ok out,last) ∧
          out.common.output = o.image ∧ out.common.inputs = inputs.inputs ∧
          out.elf.output_kind = .Executable ∧
          parse_selected I obs.lldLink trace binding diag final .Gnu hints slot banner =
            ok (.Ok (.Continue (command out banner)),last,none) ∧
          CommandHanded.told ⟨(command out banner).common,(command out banner).elf⟩
            b.dynamic.args.dynamic_data =
              ok {CommandAsked.asked (parts final) with undefined := names out.elf} ∧
          (∀ x ∈ names out.elf, x = "_start") ∧
          Policy {CommandAsked.asked (parts final) with undefined := names out.elf} := by
  obtain ⟨b,n,t,taken,c,ran,full,settled,after⟩ := handoff front roots error d domain texts
  have first : First d.first (before σ) := ⟨d.start.fresh,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨_,eq⟩ := shape domain first texts ran
  obtain ⟨_,⟨_,_,other,_,rfl⟩,actual⟩ := consume domain texts first
  rw [ran,ok.injEq] at other
  cases other
  have id : (parts t).layout.build_id = .Disabled := by
    rw [eq]
    cases strip <;> exact (defaults first).build
  refine ⟨b,n,t,taken,ran,full,settled,fun flag => ?_⟩
  obtain ⟨edge,done,ready,read,same,proj⟩ := after flag
  obtain ⟨direct,reached⟩ := tail domain first texts ran defs flag
  refine ⟨edge,done,ready,read,proj,reached,?_⟩
  intro o inputs calls
  have ordinary : (finalState t flag).common.icf ≠ .SafeThunks := by
    have icf : none = CommandOptions.folding (parts t).common.icf :=
      congrArg LinkFinish.Options.icf actual.finish
    intro bad
    change (parts t).common.icf = .SafeThunks at bad
    rw [bad] at icf
    contradiction
  have valid : ∀ e, (finalState t flag).elf_layout.build_id ≠ .Invalid e := by
    change ∀ e, (parts t).layout.build_id ≠ .Invalid e
    rw [id]; simp
  obtain ⟨out,last,run,image,files,kind⟩ :=
    DriverFinishInvoke.run c ready direct.mode direct.explicit ordinary valid calls
  have frame := (DriverFinishInvoke.frame ready ordinary (g := gnu) rfl rfl run).1
  refine ⟨out,last,run,image,files,kind,?_,?_⟩
  · have pe : obs.lldLink (finalState t flag).pe = false := congrArg DriverPreFinish.Columns.peLink direct.fields
    have ld : (finalState t flag).macho.ld64_syntax = false := congrArg DriverPreFinish.Columns.ld64 direct.fields
    exact DriverFinishParse.continued I obs.lldLink trace binding diag _ hints slot banner pe ld run
      (by rw [frame]; exact ld)
  · rw [same]
    exact finished c ready (g := gnu) rfl rfl run

#print axioms invoke
end LinkReference.Equivalence.DriverCommandReady
