import DriverReadyTailDirect
import DriverPostOptions
import DriverFirstStateCommand
import DriverPreFinishReady

/-! One GNU reader return, native Ok at bb195, and the same state on
entry to bb277. The caller supplies the BALD_INCREMENTAL observation
once. No execution of search_dirs or finish_parse is included. -/
namespace DriverReadyTail
open Aeneas Aeneas.Std Result bald_args
open LinkReference.Equivalence DriverGnuDomain
open DriverFirstState (Leaves Returns leaves)
open DriverAfterOptions (before)
open DriverParsedState (FrontCalls Ops resumed)
open DriverOptionsFinish (PS Roots written)
open DriverPreFinish (Observe Env Exit project Reaches Direct)
open BaldStageCommand (parts First)
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

variable {σ ε : Type} [Foreign σ]
  (front : FrontCalls σ) (ops : Ops) (loaded : UInt8)
  (roots : Roots) (error : PS σ → Bool → Bool → Str → ε)
  (obs : Observe σ) (env : Env)

/-- Bind the existing through result directly to the generated continuation.
A native Err is retained with its post-state and never enters the tail.
On Ok, none in the last component means an unsupported continuation. -/
def observe (args : List String) (line : Slice Str) (s : PS σ) :
    Result (Option (core.result.Result Unit ε × PS σ × Option Exit)) := do
  let reply ← DriverPostOptions.through front ops loaded roots error args line s
  match reply with
  | none => ok none
  | some (.Err e,u) => ok (some (.Err e,u,none))
  | some (.Ok (),u) => ok (some (.Ok (),u,DriverPreFinish.run (project obs u) env))

/-- s, n and t are the initial state, consumed count and actual reader
state. All later facts refer to the final state delivered by that call.
In particular delivered.projected and delivered.policy apply at bb277. -/
structure At277 (strip : Bool) (paths : List String) (line : Slice Str)
    (s : PS σ) (n : Usize) (t final : PS σ) : Prop where
  delivered : DriverPostOptions.Delivered front ops loaded roots error strip paths line s n t final
  direct : Direct obs final
  reached : Reaches obs final env final
  run : observe front ops loaded roots error obs env (argv strip paths) line s =
    ok (some (.Ok (),final,some (.next (project obs final))))
  ready : CommandEnd.Ready final (parts t)
  output : final.common.args.output = (CommandWords.lit "out").val
  hash : final.common.aux_hash = t.common.aux_hash
  version : final.common.print_version = false
  format : final.common.information.print_output_format = false
  verbose : final.elf_link.args.verbose = false
  requested : final.elf_link.args.incremental_requested = false
  pe : final.pe = s.pe
  deferred : final.last_wins = s.last_wins
  elfOrder : DriverPreFinish.elfOrder (DriverPreFinish.request final.common.orders.elf) = some true
  machoOrder : DriverPreFinish.machoOrder final.common.orders.macho.val.isEmpty = some true

variable {disk : CoreLink.Files} {strip : Bool} {paths : List String}
  {line : Slice Str} {s t : PS σ} {n : Usize}

theorem fromStart (h : Domain disk (argv strip paths))
    (first : First s (before σ)) (defs : Defaults obs (leaves s))
    (texts : List.Forall₂ CommandWords.Text line.val (argv strip paths))
    (ran : bald_args_plain.words.start s (before σ) line = ok (n,t))
    (valid : env = none ∨ env = some [48] ∨ env = some [49]) :
    At277 front ops loaded roots error obs env strip paths line s n t (written (resumed t)) := by
  have d := DriverPostOptions.fromStart front ops loaded roots error h first.fresh texts ran
  have a := direct h first defs texts d.read
  obtain ⟨_,hit,rfl,_,out,_,_,version,format,verbose,elf,mach⟩ :=
    DriverPreFinish.preFinish a d.ready valid
  obtain ⟨pe,deferred,_⟩ := frame first d.read
  refine ⟨d,a,hit,?_,hit.ready d.ready,out,rfl,version,format,verbose,
    congrArg DriverPreFinish.Columns.requested a.fields,pe,deferred,elf,mach⟩
  simp only [observe,d.run,bind_ok,a.fields,DriverPreFinish.continuation,ite_eq_left valid]

/-- The same input and native Ok with a malformed environment fail
before the order guards. The reader and native state are unchanged. -/
theorem malformed (h : Domain disk (argv strip paths))
    (first : First s (before σ)) (defs : Defaults obs (leaves s))
    (texts : List.Forall₂ CommandWords.Text line.val (argv strip paths))
    (ran : bald_args_plain.words.start s (before σ) line = ok (n,t))
    (bad : ¬(env = none ∨ env = some [48] ∨ env = some [49])) :
    observe front ops loaded roots error obs env (argv strip paths) line s =
      ok (some (.Ok (),written (resumed t),some (.error .incremental))) ∧
    ¬ ∃ u, Reaches obs (written (resumed t)) env u := by
  have d := DriverPostOptions.fromStart front ops loaded roots error h first.fresh texts ran
  have a := direct h first defs texts d.read
  refine ⟨?_,fun ⟨_,hit⟩ => bad (a.exact.mp hit).1⟩
  simp only [observe,d.run,bind_ok,a.invalid bad]

/-- Only one tuple is chosen. The fixed post-state is an expression
in its reader component. The caller's actual line stays fixed. -/
theorem fromDefaults {v : Leaves σ} (calls : Returns v) (defs : Defaults obs v)
    (h : Domain disk (argv strip paths))
    (texts : List.Forall₂ CommandWords.Text line.val (argv strip paths))
    (valid : env = none ∨ env = some [48] ∨ env = some [49]) :
    ∃ s n t, First s (before σ) ∧ leaves s = v ∧
      At277 front ops loaded roots error obs env strip paths line s n t (written (resumed t)) := by
  have quiet : BaldStageCommand.Quiet (before σ) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨s,_,first,e,⟨n,t,ran,_,_⟩,_,_⟩ := DriverFirstState.consume calls quiet h texts
  exact ⟨s,n,t,first,e,fromStart front ops loaded roots error obs env h first (e.symm ▸ defs) texts ran valid⟩

#print axioms fromStart
#print axioms malformed
#print axioms fromDefaults
end DriverReadyTail
