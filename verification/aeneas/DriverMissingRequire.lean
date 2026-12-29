import DriverProductionCommandFinish

/-! Required names are absent from BaldStage.Settings. Recover them from
the same word loop and follow the dynamic options through the translated
finish call. The default entry may enlarge undefined, independently. -/
namespace LinkReference.Equivalence.DriverMissingRequire
open Aeneas Aeneas.Std Result bald_args
open DriverGnuDomain DriverProductionCommand CommandHanded
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

variable {τ S : Type} [Foreign τ] {disk : CoreLink.Files} {paths : List String}
  {out : bald_args_finish.Finished (σ := τ)}

/-- The fragment boundaries of handedPolicy, with the actual return
retained so the caller can use its vector without inverting a name map. -/
structure Translation (d : CommandClaim.Driver τ) (disk : CoreLink.Files)
    (paths : List String) (out : bald_args_finish.Finished (σ := τ)) (S : Type) where
  options : CommandOptions.Bald τ
  dirs : List String
  taken : CommandClaim.Took d disk (argv true paths) options dirs
  state : bald_args_state.ParseState (σ := τ)
  ready : CommandEnd.Ready state options
  rest : bald_args_finish.Rest (σ := τ) S
  grammar : bald_args_finish.Grammar
  gnu : grammar.gnu = true
  elf : grammar.elf = true
  start : S
  last : S
  run : bald_args_finish.finish rest state grammar start = ok (.Ok out,last)

theorem translated {d : CommandClaim.Driver τ} (domain : Domain disk (argv true paths))
    (t : Translation d disk paths out S) :
    BaldStageCommand.settings t.options (argv true paths) = projected true paths ∧
    out.elf.dynamic.require_defined.val = [] ∧
    out.elf.layout.gc_sections = false := by
  obtain ⟨b,took,carried,_,_,proj⟩ := read d domain
  have same := (t.taken.unique took).1
  subst b
  obtain ⟨u,ends⟩ := CommandSteps.finish_view t.ready.simple t.ready.targets t.gnu t.elf t.run
  obtain ⟨states,kind,left,debug,hash,dirs,made,errors,lib,o,done,fragment,built,last⟩ :=
    CommandEnd.finished t.ready ends
  obtain ⟨_,passed,_⟩ := CommandFinish.Finished.passed carried done
  obtain ⟨other,built',hands⟩ := handed (s := states) (by rw [done.z]; exact carried.elf.2.2)
    kind left debug hash dirs u.input.link_static u.input.as_needed
  obtain rfl : made = other := by simpa using built.symm.trans built'
  have order : made.layout.section_ordering_script = none := by rw [hands.layout]; exact fragment
  have move : made.dynamic.require_defined = t.options.dynamic.args.require_defined := by
    rw [hands.dynamic]
    exact passed.kept.required
  refine ⟨proj,?_,?_⟩
  · rw [last order,move,← carried.more.required]
    rfl
  · rw [last order,hands.layout]
    exact done.kept.gc.trans carried.gc

#print axioms translated
end LinkReference.Equivalence.DriverMissingRequire
