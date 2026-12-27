import CommandCases
import DriverPostOptions
import DriverOptionsFinishPC

/-! Instantiate the live caller and provider. Exercise both the parser
and the native wrapper, including a wrong-state splice and an Err. -/
namespace DriverPostOptions
open Aeneas Aeneas.Std Result bald_args
open LinkReference.Equivalence DriverGnuDomain
open LinkReference.Equivalence.DriverPositiveExample.PC (files)
open DriverParsedState (FrontCalls Ops resumed)
open DriverOptionsFinish (PS Roots AtCall finishOptions)
open DriverAfterOptions (before linked)
open private pair from DriverOptionsFinishPC
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

section
variable {σ ε : Type} [Foreign σ] {front : FrontCalls σ} {ops : Ops} {loaded : UInt8}
  {roots : Roots} {error : PS σ → Bool → Bool → Str → ε}
  {strip : Bool} {paths : List String} {line : Slice Str} {s t final : PS σ} {n : Usize}

/-- Flipping only strip_all preserves all six AtCall equalities. It
still cannot be the state delivered by the reached call edge. -/
theorem splice (d : Delivered front ops loaded roots error strip paths line s n t final) :
    let u := resumed t
    let wrong := {u with common.args.strip_all := !u.common.args.strip_all}
    AtCall u wrong ∧ linked u 0 ≠ ok (.call wrong false true) := by
  intro u wrong
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,fun bad => ?_⟩
  have eq := d.call.symm.trans bad
  have e : u = wrong := (DriverAfterOptions.Exit.call.inj (CommandSteps.of_ok eq)).1
  have bit : u.common.args.strip_all = !u.common.args.strip_all :=
    congrArg (fun a : PS σ => a.common.args.strip_all) e
  cases h : u.common.args.strip_all <;> simp [h] at bit

/-- A foreign final state with the opposite strip choice cannot be
substituted even if the view used by Ready is identical. -/
theorem different (d : Delivered front ops loaded roots error strip paths line s n t final)
    (other : PS σ) (wrong : other.common.args.strip_all ≠ strip) :
    through front ops loaded roots error (argv strip paths) line s ≠ ok (some (.Ok (),other)) := by
  rw [d.run]
  intro eq
  have state := (Prod.mk.inj (Option.some.inj (CommandSteps.of_ok eq))).2
  subst other
  exact wrong d.stripAll

/-- Change just the native mode at the actual reached argument. The
wrapper now returns the formatted conflict with the two actual flags. -/
theorem conflict (h : Domain disk (argv strip paths))
    (fresh : bald_args_state.ParseState.Insts.CoreDefaultDefault.default = ok s)
    (texts : List.Forall₂ CommandWords.Text line.val (argv strip paths))
    (d : Delivered front ops loaded roots error strip paths line s n t final) :
    let bad := {resumed t with common.mode := .Lld ⟨true,true,false⟩}
    finishOptions roots error bad false true =
      ok (.Err (error bad false true (toStr "-shared and -pie may not be used together")),bad) := by
  intro bad
  have start : BaldStageCommand.First s (before σ) := ⟨fresh,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨_,_,run,_,empty,ld,out,_⟩ := DriverOptionsFinish.read h start texts
  rw [d.read,ok.injEq] at run
  cases run
  have noChange : DriverOptionsFinish.syslibroots roots bad.macho = bad.macho :=
    DriverOptionsFinish.emptyRoots roots empty
  have refused := DriverOptionsFinish.conflict roots error false true (s := bad) ld out rfl
  simp only [noChange] at refused
  exact refused

end

/-- First, the line, the exact Continue payload and the final state all
exist under the CommandCases interpretation, for either strip choice. -/
theorem pc32 {ε : Type} (strip : Bool) (front : FrontCalls Unit) (ops : Ops) (loaded : UInt8)
    (roots : Roots) (error : PS Unit → Bool → Bool → Str → ε) :
    let args := argv strip ["a.o","b.o"]
    Domain files args ∧ ∃ (s : PS Unit) (line : Slice Str), ∃ n t,
      bald_args_state.ParseState.Insts.CoreDefaultDefault.default = ok s ∧
      List.Forall₂ CommandWords.Text line.val args ∧
      Delivered front ops loaded roots error strip ["a.o","b.o"] line s n t
        (DriverOptionsFinish.written (resumed t)) := by
  intro args
  have h := pair strip
  obtain ⟨s,_,start⟩ := DriverOptionsFinish.initial
  obtain ⟨_,line,texts,_⟩ := DriverProductionCommand.invocation h start.fresh
  obtain ⟨k,t,d⟩ := domain front ops loaded roots error h start.fresh texts
  exact ⟨h,s,line,k,t,start.fresh,texts,d⟩

private def run (strip : Bool) : Bool :=
  let args := argv strip ["a.o","b.o"]
  let line := Slice.from (args.map CommandWords.lit) (by cases strip <;> simp [args,argv] <;> scalar_tac)
  let front : FrontCalls Unit := ⟨fun _ _ _ _ => none,fun _ _ => none⟩
  let ops : Ops := ⟨fun h _ => h,fun v _ => v,fun _ _ => ([],.error "unexpected package")⟩
  let roots : Roots := ⟨fun _ _ => false, fun _ => none⟩
  match (do
    let s ← bald_args_state.ParseState.Insts.CoreDefaultDefault.default
    through front ops 15 roots (fun _ _ _ _ => ()) args line s).match with
  | .ok (some (.Ok _,u)) =>
    u.input.inputs.val.length == 2 && u.common.args.output == (toStr "out").val &&
    u.common.args.strip_all == strip && !u.common.args.strip_debug &&
    !u.common.cross_driver_options && !u.optimization.args.gold && !u.elf_layout.args.control.dot_addresses
  | _ => false

#guard run false
#guard run true
#print axioms splice
#print axioms different
#print axioms conflict
#print axioms pc32
end DriverPostOptions
