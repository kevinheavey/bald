import DriverOptionsFinishDirect
import DriverGnuDomainExamples
import CommandCases

/-! Instantiate both strip settings with the repository's live x86-64
PC32 caller and its provider. No successful parse, finish, selection or
link result is among the hypotheses. -/
namespace DriverOptionsFinish
open Aeneas Aeneas.Std Result bald_args
open CommandWords (lit Text)
open CommandTaken (text_lit)
open BaldStageCommand (First parts)
open DriverParsedState (parse trace resumed FrontCalls Ops)
open LinkReference.Equivalence.DriverGnuDomain (Domain argv caller callee)
open LinkReference.Equivalence.DriverPositiveExample.PC (files first)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The existing CommandCases interpretation actually constructs the
initial state and the before record. This witnesses the First premise
without any assumptions about the results of parsing or finishing. -/
theorem initial : ∃ s : PS Unit, ∃ w, BaldStageCommand.First s w := by
  have names : bald_symbol_list.SymbolList.Insts.CoreDefaultDefault.default (σ := Unit) = ok () := rfl
  obtain ⟨_,i,_⟩ := CommandStart.input
  obtain ⟨_,c,_⟩ := CommandStart.common
  obtain ⟨_,l,_⟩ := CommandStart.layout names
  obtain ⟨_,k,_⟩ := CommandStart.link
  obtain ⟨_,d,_⟩ := CommandStart.dynamic (σ := Unit)
  obtain ⟨_,m,_⟩ := CommandStart.macho
  obtain ⟨_,o,_⟩ := CommandStart.optimization
  have existsState : ∃ s : PS Unit, bald_args_state.ParseState.Insts.CoreDefaultDefault.default = ok s := by
    simp only [bald_args_state.ParseState.Insts.CoreDefaultDefault.default,i,c,l,k,d,m,o,
      bald_args_common.IgnoredArgs.Insts.CoreDefaultDefault.default,
      bald_args_state.DiagnosticsState.Insts.CoreDefaultDefault.default,
      bald_args_elf.DiagnosticsArgs.Insts.CoreDefaultDefault.default,
      bald_args_common.side_output.SideOutput.Insts.CoreDefaultDefault.default,
      bald_args_common.side_output.Destination.Insts.CoreDefaultDefault.default,
      bald_args_state.ScriptState.Insts.CoreDefaultDefault.default,
      bald_script_text.replay.InsertScripts.Insts.CoreDefaultDefault.default,Pair.Insts.CoreDefaultDefault.default,
      bald_args_state.pe_sizes.SizeErrors.Insts.CoreDefaultDefault.default,
      show bald_args_pe.PeArgs.Insts.CoreDefaultDefault.default (σ := Unit) = ok () from rfl,
      show bald_args_pe.entry.Request.Insts.CoreDefaultDefault.default (σ := Unit) = ok () from rfl,
      show bald_args_last_wins.Deferred.Insts.CoreDefaultDefault.default (σ := Unit) = ok () from rfl,
      core.default.DefaultBool.default,core.option.Option.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default,bind_ok]
    exact ⟨_,rfl⟩
  obtain ⟨s,eq⟩ := existsState
  exact ⟨s,⟨none,none,none,{s.input.native_argv with active := false},alloc.vec.Vec.new _,false,true⟩,
    eq,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms initial

private theorem pair (strip : Bool) : Domain files (argv strip ["a.o","b.o"]) := by
  refine ⟨strip,["a.o","b.o"],rfl,by decide,by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide +kernel,by decide +kernel,rfl,first,by kernel_rfl,caller⟩
  · exact ⟨by decide +kernel,by decide +kernel,rfl,LinkShared.second,by kernel_rfl,callee⟩

theorem pc32 {σ ε : Type} [Foreign σ] (strip : Bool)
    (roots : Roots) (error : PS σ → Bool → Bool → Str → ε)
    (front : FrontCalls σ) (ops : Ops) (loaded : UInt8) {s : PS σ} {w} (start : First s w) :
    let args := argv strip ["a.o","b.o"]
    ∃ line : Slice Str, List.Forall₂ Text line.val args ∧
      ∃ n t, bald_args_plain.words.start s w line = ok (n,t) ∧ n.val = line.val.length ∧
        parse front ops loaded args line s w = ok (.continued (trace loaded) (resumed t)) ∧
        finishOptions roots error (resumed t) false true = ok (.Ok (),written (resumed t)) ∧
        (written (resumed t)).optimization.args.gold = false ∧
        (written (resumed t)).common.cross_driver_options = false ∧
        CommandEnd.Ready (written (resumed t)) (parts t) := by
  intro args
  let line := Slice.from (args.map lit) (by cases strip <;> simp [args,argv] <;> scalar_tac)
  have short : ∀ a ∈ args, a.toByteArray.size ≤ 64 := by
    cases strip <;> simp [args,argv] <;> decide +kernel
  have text : List.Forall₂ Text line.val args := by
    simp only [line,Slice.from_val]
    clear line
    generalize args = xs at short ⊢
    induction xs with
    | nil => exact .nil
    | cons a xs ih =>
      exact .cons (text_lit (short a List.mem_cons_self)) (ih fun y h => short y (List.mem_cons_of_mem _ h))
  exact ⟨line,text,continued roots error false true front ops loaded (pair strip) start text⟩

#print axioms pc32
end DriverOptionsFinish
