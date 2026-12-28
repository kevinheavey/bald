import DriverReadyTailFields
import DriverOptionsFinishDirect

/-! The two foreign observations are attached to the initial leaves.
All other Direct columns follow from the actual start return. -/
namespace DriverReadyTail
open Aeneas Aeneas.Std Result bald_args
open BaldStageCommand (First parts)
open LinkReference.Equivalence.DriverGnuDomain (Domain)
open LinkReference.Equivalence.DriverFirstState (leaves)
open DriverPreFinish (Observe Direct project)
open DriverOptionsFinish (PS written)
open DriverParsedState (resumed)
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

variable {σ : Type} [Foreign σ] {s t : PS σ} {obs : Observe σ}
  {w : bald_args_plain.words.Before (σ := σ)} {line : Slice Str} {n : Usize}

/-- The prefix, optional strip word and file loop give the same guard
values. The file loop can change inputs, which are not projected here.
The parser clears cross_driver_options and native finish copies gold. -/
theorem direct {disk args} (h : Domain disk args) (first : First s w)
    (defs : Defaults obs (leaves s))
    (texts : List.Forall₂ CommandWords.Text line.val args)
    (ran : bald_args_plain.words.start s w line = ok (n,t)) :
    Direct obs (written (resumed t)) := by
  obtain ⟨pe,deferred,sizes⟩ := frame first ran
  obtain ⟨version,format,elf,mach,verbose,em,filter,aux,pending,installed,profile⟩ := initial first
  obtain ⟨_,_,read,_,_,ld,out,_,mode,_⟩ := DriverOptionsFinish.read h first texts
  rw [ran,ok.injEq] at read
  cases read
  obtain ⟨strip,i,eq⟩ := DriverOptionsFinish.partsAt h first texts ran
  have c := congrArg CommandOptions.Bald.common eq
  have l := congrArg CommandOptions.Bald.link eq
  have d := congrArg CommandOptions.Bald.dynamic eq
  have o := congrArg CommandOptions.Bald.optimization eq
  have explicit : t.common.args.output_explicit = true := by
    change (parts t).common.args.output_explicit = true
    rw [eq]
    cases strip <;> rfl
  refine ⟨mode,explicit,?_⟩
  have lld : obs.lldLink t.pe = false := pe ▸ defs.pe
  have empty : obs.empty t.last_wins = true := deferred ▸ defs.deferred
  change project obs t = DriverPreFinish.direct t.common.aux_hash.val.toUInt64
  unfold project
  rw [lld,empty,sizes,ld,out]
  change t.common = _ at c
  change t.elf_link = _ at l
  change t.elf_dynamic = _ at d
  change t.optimization = _ at o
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

#print axioms direct
end DriverReadyTail
