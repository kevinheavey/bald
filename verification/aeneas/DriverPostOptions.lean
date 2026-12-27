import DriverAfterOptions
import DriverOptionsFinishDirect

/-! Join the three extracted fragments at the same reader result. The
input is the quiet GNU front slice, with an empty unknown-option vector
and the parse_link environment of DriverAfterOptions.linked. The parse
fragment starts at words::start. The last operation is finish_options. -/
namespace DriverPostOptions
open Aeneas Aeneas.Std Result bald_args
open LinkReference.Equivalence DriverGnuDomain
open DriverParsedState (FrontCalls Ops resumed trace parse)
open DriverOptionsFinish (PS Roots AtCall finishOptions written)
open DriverAfterOptions (before linked watched)
open BaldStageCommand (parts First)
open CommandSteps (view)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable {σ ε : Type} [Foreign σ]
  (front : FrontCalls σ) (ops : Ops) (loaded : UInt8)
  (roots : Roots) (error : PS σ → Bool → Bool → Str → ε)
  {disk : CoreLink.Files} {strip : Bool} {paths : List String}
  {line : Slice Str} {s t a : PS σ} {n : Usize}

/-- Bind only the Continue and call edges. None denotes leaving this
slice. Preserve the native Result and its post-state even for Err. -/
def through (args : List String) (line : Slice Str) (s : PS σ) :
    Result (Option (core.result.Result Unit ε × PS σ)) := do
  let reply ← parse front ops loaded args line s (before σ)
  match reply with
  | .continued _ u =>
    let edge ← linked u 0
    match edge with
    | .call a pe linking =>
      let result ← finishOptions roots error a pe linking
      ok (some result)
    | _ => ok none
  | _ => ok none

/-- The parser clears cross_driver_options. No observed guard, including
the old dot_addresses bit, changes under this update. -/
theorem resumedFields (t : PS σ) : watched (resumed t) = watched t := rfl

/-- Recover the actual argument from the call edge. In particular the six
fields, the view and the build ID are conclusions about that argument. -/
theorem atCall (h : Domain disk (argv strip paths))
    (fresh : bald_args_state.ParseState.Insts.CoreDefaultDefault.default = ok s)
    (texts : List.Forall₂ CommandWords.Text line.val (argv strip paths))
    (ran : bald_args_plain.words.start s (before σ) line = ok (n,t))
    {u : PS σ} {log pe linking}
    (reply : parse front ops loaded (argv strip paths) line s (before σ) = ok (.continued log u))
    (edge : linked u 0 = ok (.call a pe linking)) :
    u = resumed t ∧ log = trace loaded ∧ a = u ∧ pe = false ∧ linking = true ∧
    AtCall u a ∧ view a = view u ∧ a.elf_layout.build_id = t.elf_layout.build_id ∧
    a.common.args.strip_all = strip ∧ a.common.args.strip_debug = t.common.args.strip_debug := by
  have start : First s (before σ) := ⟨fresh,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨_,parsed,_,_,_,read,_,rfl,_⟩ := DriverParsedState.domain front ops loaded h start texts
  rw [ran,ok.injEq] at read
  cases read
  rw [parsed,ok.injEq] at reply
  cases reply
  have invoked : DriverProductionCommand.invoke s line = ok (n,t) := by
    simp only [DriverProductionCommand.invoke,(DriverProductionCommand.selected h).2,bind_ok]
    exact ran
  obtain ⟨called,bit⟩ := DriverAfterOptions.finishStrip h fresh texts invoked (resumedFields t) rfl
  rw [called,ok.injEq] at edge
  cases edge
  exact ⟨rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,bit,rfl⟩

/-- Downstream users can project the precise final state, or consume its
Ready proof relative to the original reader parts. -/
structure Delivered (strip : Bool) (paths : List String) (line : Slice Str)
    (s : PS σ) (n : Usize) (t final : PS σ) : Prop where
  read : bald_args_plain.words.start s (before σ) line = ok (n,t)
  full : n.val = line.val.length
  parsed : parse front ops loaded (argv strip paths) line s (before σ) =
    ok (.continued (trace loaded) (resumed t))
  call : linked (resumed t) 0 = ok (.call (resumed t) false true)
  finish : finishOptions roots error (resumed t) false true = ok (.Ok (),final)
  run : through front ops loaded roots error (argv strip paths) line s = ok (some (.Ok (),final))
  state : final = written (resumed t)
  ready : CommandEnd.Ready final (parts t)
  sameView : view final = view t
  build : final.elf_layout.build_id = t.elf_layout.build_id
  stripAll : final.common.args.strip_all = strip
  stripDebug : final.common.args.strip_debug = t.common.args.strip_debug
  output : CommandOptions.Path final.common.args.output "out"
  gold : final.optimization.args.gold = false
  cross : final.common.cross_driver_options = false
  policy : DriverProductionCommand.Policy (CommandAsked.asked (parts final))
  projected : BaldStageCommand.settings (parts final) (argv strip paths) =
    DriverProductionCommand.projected strip paths

theorem domain (h : Domain disk (argv strip paths))
    (fresh : bald_args_state.ParseState.Insts.CoreDefaultDefault.default = ok s)
    (texts : List.Forall₂ CommandWords.Text line.val (argv strip paths)) :
    ∃ n t, Delivered front ops loaded roots error strip paths line s n t (written (resumed t)) := by
  have start : First s (before σ) := ⟨fresh,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨k,u,ran,full,parsed,_,finish⟩ :=
    DriverOptionsFinish.domain roots error false true front ops loaded h start texts
  have invoked : DriverProductionCommand.invoke s line = ok (k,u) := by
    simp only [DriverProductionCommand.invoke,(DriverProductionCommand.selected h).2,bind_ok]
    exact ran
  obtain ⟨_,policy,projected,edge⟩ := DriverAfterOptions.direct h fresh texts invoked (resumedFields u)
  obtain ⟨_,_,_,_,_,fields,same,build,bit,debug⟩ :=
    atCall front ops loaded h fresh texts ran parsed edge
  obtain ⟨done_,gold,kept,ready⟩ := finish _ fields
  obtain ⟨_,carried,_⟩ := DriverAfterOptions.readQuiet h fresh texts invoked
  refine ⟨k,u,ran,full,parsed,edge,done_,?_,rfl,ready same build,kept,build,bit,debug,
    carried.output,gold,rfl,policy,projected⟩
  simp only [through,parsed,edge,done_,bind_ok]

/-- Use an already reached reader state without choosing another
witness for the final state. -/
theorem fromStart (h : Domain disk (argv strip paths))
    (fresh : bald_args_state.ParseState.Insts.CoreDefaultDefault.default = ok s)
    (texts : List.Forall₂ CommandWords.Text line.val (argv strip paths))
    (ran : bald_args_plain.words.start s (before σ) line = ok (n,t)) :
    Delivered front ops loaded roots error strip paths line s n t (written (resumed t)) := by
  obtain ⟨_,_,d⟩ := domain front ops loaded roots error h fresh texts
  have same := d.read.symm.trans ran
  rw [ok.injEq] at same
  cases same
  exact d

#print axioms resumedFields
#print axioms atCall
#print axioms domain
#print axioms fromStart
end DriverPostOptions
