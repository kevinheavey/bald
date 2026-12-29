import DriverCommandReady
import DriverReadyTailFields
import DriverPreFinishReady

/-! Recover the pre-finish guards on the state given by handoff. Only the
two observations of the foreign defaults come from outside. Use the
DriverPreFinish generator with the words_value closure check from
73a474ec28 and the PE slot and slot controls of the matching Rust tree. -/
namespace LinkReference.Equivalence.DriverCommandReady
open Aeneas Aeneas.Std Result bald_args
open DriverGnuDomain
open DriverAfterOptions (before)
open DriverOptionsFinish (PS)
open DriverPreFinish (Observe project Reaches Env)
open BaldStageCommand (First parts)
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

variable {σ : Type} [Foreign σ] {s t : PS σ}
  {disk : CoreLink.Files} {strip : Bool} {paths : List String}
  {line : Slice Str} {n : Usize} {obs : Observe σ}

/-- No separate field agreements at the entry to bb195. Both the environment
test and the equality of the state at bb277 are consequences. -/
theorem tail (domain : Domain disk (argv strip paths)) (first : First s (before σ))
    (texts : List.Forall₂ CommandWords.Text line.val (argv strip paths))
    (ran : bald_args_plain.words.start s (before σ) line = ok (n,t))
    (defs : DriverReadyTail.Defaults obs (DriverFirstState.leaves s)) (flag : Bool) :
    let final := finalState t flag
    DriverPreFinish.Direct obs final ∧
    ∀ (env : Env) u, Reaches obs final env u ↔
      (env = none ∨ env = some [48] ∨ env = some [49]) ∧ u = final := by
  obtain ⟨pe,deferred,sizes⟩ := DriverReadyTail.frame first ran
  obtain ⟨version,format,elf,mach,verbose,em,filter,aux,pending,installed,profile⟩ :=
    DriverReadyTail.initial first
  obtain ⟨_,eq⟩ := shape domain first texts ran
  have ld := (BaldStageCommand.starts first (k := 0) (m := 0)
    ⟨by scalar_tac,by scalar_tac⟩).1.elf
  have fields : (parts t).common.mode = .Gnu (.Executable false) ∧
      (parts t).common.args.output_explicit = true ∧ (parts t).macho.ld64_syntax = false ∧
      (parts t).macho.output_option = none := by
    rw [eq]
    cases strip <;> exact ⟨rfl,rfl,ld.1,ld.2.1⟩
  obtain ⟨mode,explicit,syntaxOff,out⟩ := fields
  have direct : DriverPreFinish.Direct obs (finalState t flag) := by
    refine ⟨mode,explicit,?_⟩
    have lld : obs.lldLink t.pe = false := pe ▸ defs.pe
    have empty : obs.empty t.last_wins = true := deferred ▸ defs.deferred
    change project obs t = DriverPreFinish.direct t.common.aux_hash.val.toUInt64
    unfold project
    dsimp only [parts] at syntaxOff out
    rw [lld,empty,sizes,syntaxOff,out]
    have c := congrArg CommandOptions.Bald.common eq
    have l := congrArg CommandOptions.Bald.link eq
    have d := congrArg CommandOptions.Bald.dynamic eq
    have o := congrArg CommandOptions.Bald.optimization eq
    dsimp only [parts] at c l d o
    rw [c,l,d,o]
    cases strip <;>
      change DriverPreFinish.Columns.mk (DriverPreFinish.bytes (CommandWords.lit "out").val)
        s.common.aux_hash.val.toUInt64 false false false s.optimization.args.emulation.isSome
        s.common.information.print_output_format s.elf_link.args.verbose s.common.print_version
        s.elf_dynamic.args.filter.val.isEmpty s.elf_dynamic.args.auxiliary.val.isEmpty
        false false false true (DriverPreFinish.request s.common.orders.elf)
        s.common.orders.macho.val.isEmpty
        (DriverPreFinish.balance s.common.orders.balanced)
        (DriverPreFinish.balance s.optimization.args.balanced_order)
        s.common.orders.temporal_profile.isSome = DriverPreFinish.direct s.common.aux_hash.val.toUInt64
    all_goals
      rw [em,format,verbose,version,filter,aux,elf,mach,pending,installed,profile,
        show DriverPreFinish.bytes (CommandWords.lit "out").val = [111,117,116] by decide +kernel]
      rfl
  exact ⟨direct,fun _ _ => direct.exact⟩

#print axioms tail
end LinkReference.Equivalence.DriverCommandReady
