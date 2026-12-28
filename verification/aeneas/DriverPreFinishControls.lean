import DriverPreFinishState
import CommandCases
import CommandSteps
import DriverGnuDomain

/-! Nonvacuity at the real translated word-reader boundary. These controls
do not run intervening settlement or finish_options. The two opaque
components use empty GNU defaults in the CommandCases instance. -/
namespace DriverPreFinish.Controls
open Aeneas Aeneas.Std Result bald_args
open LinkReference.Equivalence.DriverGnuDomain (argv)

private def pair (strip : Bool) : Option (State Unit) :=
  let args := argv strip ["a.o","b.o"]
  let line := Slice.from (args.map fun w => if h : w.toByteArray.size ≤ U32.max then toStr w h else toStr "") (by
    simp [args,argv]
    split <;> simp <;> scalar_tac)
  match (do
    let s ← bald_args_state.ParseState.Insts.CoreDefaultDefault.default (σ := Unit)
    bald_args_plain.words.start s ⟨none,none,none,s.input.native_argv,alloc.vec.Vec.new _,false,true⟩ line).match with
  | .ok (n,t) => if n.val == args.length then some t else none
  | _ => none

/-- Executable premises of Ready for the unchanged parts of a direct pair. -/
def plain (s : State Unit) : Bool :=
  let v := CommandSteps.view s
  v.thumb.isNone && !v.power && !v.metal && v.fragment.isNone &&
    v.exprs.val.isEmpty && v.ordered.val.isEmpty && v.dynamic.defsym_aliases.val.isEmpty &&
    v.format.isNone && v.sections.isNone && !v.replaces && v.called.isNone &&
    v.startup.isNone && v.events.val.isEmpty && s.script.script_targets.val.isEmpty &&
    s.elf_dynamic.exports.val.isEmpty && !s.elf_dynamic.dynamic_list_explicit

theorem simple {s : State Unit} (p : plain s) (m : s.common.mode = .Gnu (.Executable false)) :
    CommandSteps.Simple (CommandSteps.view s) ∧ s.script.script_targets.val = [] ∧
    s.elf_dynamic.exports.val = [] ∧ s.elf_dynamic.dynamic_list_explicit = false := by
  simp [plain] at p
  refine ⟨?_,by tauto,by tauto,by tauto⟩
  constructor
  · exact ⟨_,m⟩
  all_goals tauto

#print axioms simple

def defaults : Observe Unit := ⟨fun _ => false,fun _ => true⟩

def executable (s : State Unit) : Bool :=
  match s.common.mode with | .Gnu (.Executable false) => true | _ => false

def eligible (s : State Unit) : Bool :=
  plain s && executable s && s.common.args.output_explicit &&
    project defaults s == direct s.common.aux_hash.val.toUInt64

theorem witness {s : State Unit} (ok : eligible s) : Direct defaults s ∧ plain s := by
  simp only [eligible,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨p,m⟩,e⟩,f⟩ := ok
  refine ⟨⟨?_,e,f⟩,p⟩
  unfold executable at m
  split at m
  · assumption
  · contradiction

#print axioms witness

/-- Change only the ordering inputs on a translated pair. A temporal
profile would require a read. Pending compression is transferred even
with no section names, and replaces any previous optimization setting. -/
private def orderCheck (s : State Unit) : Bool :=
  let profile := { s with common.orders.temporal_profile := some "profile" }
  let pending := { s with common.orders.balanced.compression := .Function }
  let installed := { s with optimization.args.balanced_order.compression := .Function }
  let sections := { s with common.orders.balanced.sections := .from [⟨(),7#u32,some 2#u32⟩] (by simp; scalar_tac) }
  let graph := { sections with common.orders.elf := some (.CallGraph (toStr "graph")) }
  let moved := updated pending s.common.args.output
  let cleared := updated installed s.common.args.output
  run (project defaults profile) none == none &&
    run (project defaults graph) none == some (.error .elf) &&
    run (project defaults sections) none ==
      some (.next (project defaults (updated sections s.common.args.output))) &&
    !(eligible pending) && !(eligible installed) &&
    (project defaults moved).installed == ⟨true,false⟩ &&
    (project defaults moved).pending == unbalanced &&
    run (project defaults pending) none == some (.next (project defaults moved)) &&
    eligible cleared && run (project defaults installed) none == some (.next (project defaults cleared))

/-- With the same GNU state and dash output, only the lld_link
observation changes. It decides whether bb200 skips the rewrite. -/
private def dashCheck (s : State Unit) : Bool :=
  let dash := { s with common.args.output := (toStr "-").val }
  let gnu := project defaults dash
  let lld := project { defaults with lldLink := fun _ => true } dash
  run gnu none == some (.next { gnu with output := [46,47,45] }) &&
    run lld none == some (.next lld) && lld.output == [45]

private def check (strip : Bool) : Bool :=
  match pair strip with
  | none => false
  | some s =>
    let c := project defaults s
    eligible s && orderCheck s && dashCheck s && s.common.args.strip_all == strip && s.elf_layout.static_mode &&
      s.input.inputs.val.length == 2 && run c none == some (.next c) &&
      run c (some [50]) == some (.error .incremental) &&
      run (project {defaults with empty := fun _ => false} s) none == some (.error .deferred)

#guard check false
#guard check true
end DriverPreFinish.Controls
