import DriverCommandReady

/-! Read all system settings on the actual Finished value. The list
of undefined names has a special role. The driver can add the default
entry to it, so its final value is taken from the actual ELF arguments. -/
namespace LinkReference.Equivalence.DriverCommandReady
open Aeneas Aeneas.Std Result bald_args
open DriverGnuDomain DriverProductionCommand CommandOptions CommandHanded
open DriverCommandReadyFront (FrontCalls frontWith)
open DriverOptionsFinish (PS Roots finishOptions)
open BaldStageCommand (parts settings)

variable {σ ε R : Type} [Foreign σ] {disk : CoreLink.Files}
  {strip : Bool} {paths : List String} {line : Slice Str}
  {s : PS σ} {b : Bald σ}
  {I : bald_args_finish.Rest (σ := σ) R} {g : bald_args_finish.Grammar}
  {r last : R} {out : bald_args_finish.Finished (σ := σ)}

def names (a : bald_args_elf.ElfArgs (σ := σ)) :=
  a.dynamic.undefined.val.map fun v => CoreLink.ofLetters (v.val.map (·.val))

/-- Keep the entire settings record, including all fields outside Policy.
Any additional undefined name denotes the default entry point. -/
theorem finished (c : Carries (scanned strip paths) b) (ready : CommandEnd.Ready s b)
    (gnu : g.gnu = true) (elf : g.elf = true)
    (run : bald_args_finish.finish I s g r = ok (.Ok out,last)) :
    told ⟨out.common,out.elf⟩ b.dynamic.args.dynamic_data =
      ok {CommandAsked.asked b with undefined := names out.elf} ∧
    (∀ x ∈ names out.elf, x = "_start") ∧
    Policy {CommandAsked.asked b with undefined := names out.elf} := by
  obtain ⟨u,ends⟩ := CommandSteps.finish_view ready.simple ready.targets gnu elf run
  obtain ⟨states,kind,left,debug,hash,dirs,made,errors,lib,o,done,fragment,built,lastEq⟩ :=
    CommandEnd.finished ready ends
  obtain ⟨more,p,entry⟩ := CommandFinish.Finished.passed c done
  obtain ⟨other,built',hands⟩ := handed (s := states) (by rw [done.z]; exact c.elf.2.2)
    kind left debug hash dirs u.input.link_static u.input.as_needed
  obtain rfl : made = other := by simpa using built.symm.trans built'
  have whole : partly b.common.mode = false := congrArg LinkFinish.Options.relocatable c.finish.symm
  have seen := told_same c rfl whole p hands
  have empty : b.dynamic.args.undefined.val = [] := List.eq_nil_of_length_eq_zero c.forced.length_eq
  have noneAsked : (CommandAsked.asked b).undefined = [] := by
    change b.dynamic.args.undefined.val.map _ = []
    rw [empty]; rfl
  have es : (CommandAsked.asked b).entry = none := by
    simp only [CommandAsked.asked,show b.common.args.entry = .DriverDefault from c.entry]
  rw [lastEq (by rw [hands.layout]; exact fragment)]
  have eq : names made = more.map fun v => CoreLink.ofLetters (v.val.map (·.val)) := by
    unfold names
    rw [hands.dynamic]
    change states.elf_dynamic.args.undefined.val.map _ = _
    rw [p.undefined,empty,List.nil_append]
  rw [noneAsked,List.nil_append] at seen
  refine ⟨?_,?_,?_⟩
  · change told ⟨out.common,made⟩ _ = _ at seen
    rw [← eq] at seen
    exact seen
  · intro x h
    change x ∈ names made at h
    rw [eq] at h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    rw [(entry v hv).1,es]
    rfl
  · obtain ⟨a,b,c,d,e,f,g,h⟩ := policy c
    exact ⟨a,b,c,d,e,f,g,h⟩

/-- Apply finish directly at the actual finish_options result. Neither
Took nor Ready nor the success of either preceding fragment is assumed. -/
theorem through (front : FrontCalls σ) (roots : Roots)
    (error : PS σ → Bool → Bool → Str → ε)
    (d : CommandClaim.Driver σ) (domain : Domain disk (argv strip paths))
    (texts : List.Forall₂ CommandWords.Text line.val (argv strip paths)) :
    ∃ b n t, CommandClaim.Took d disk (argv strip paths) b [] ∧
      bald_args_plain.words.start d.first (DriverAfterOptions.before σ) line = ok (n,t) ∧
      n.val = line.val.length ∧ frontWith front t = some ([],.ok t) ∧
      ∀ flag, let final := finalState t flag
        DriverAfterOptions.linked (reply t flag) 0 = ok (.call (reply t flag) false true) ∧
        finishOptions roots error (reply t flag) false true = ok (.Ok (),final) ∧
        CommandEnd.Ready final b ∧
        CommandAsked.read d disk (argv strip paths) = some (CommandAsked.asked (parts final)) ∧
        settings (parts final) (argv strip paths) = projected strip paths ∧
        ∀ (I : bald_args_finish.Rest (σ := σ) R) (g : bald_args_finish.Grammar) (r last : R) out,
          g.gnu = true → g.elf = true →
          bald_args_finish.finish I final g r = ok (.Ok out,last) →
          out.common.allow_multiple_def = false ∧ out.common.no_warnings = false ∧
          out.elf.layout.gc_sections = false ∧ out.elf.layout.section_ordering_script = none ∧
          told ⟨out.common,out.elf⟩ b.dynamic.args.dynamic_data =
            ok {CommandAsked.asked (parts final) with undefined := names out.elf} ∧
          (∀ x ∈ names out.elf, x = "_start") ∧
          Policy {CommandAsked.asked (parts final) with undefined := names out.elf} := by
  obtain ⟨b,n,t,taken,c,ran,full,settled,after⟩ := handoff front roots error d domain texts
  refine ⟨b,n,t,taken,ran,full,settled,fun flag => ?_⟩
  obtain ⟨edge,done,ready,read,same,proj⟩ := after flag
  refine ⟨edge,done,ready,read,proj,?_⟩
  intro I g r last out gnu elf run
  obtain ⟨multiple,quiet,gc,order,_⟩ := DriverProductionCommand.finish c ready gnu elf run
  refine ⟨multiple,quiet,gc,order,?_⟩
  rw [same]
  exact finished c ready gnu elf run

#print axioms finished
#print axioms through
end LinkReference.Equivalence.DriverCommandReady
