import DriverCommandInit
import DriverFinishInvokeReady

/-! Use the actual DriverCommandInit.Reached record of the PC pair.
The launch supplies the bare GNU frame (Launch.reached after rewriting
Launch.cut), the same slice, and DriverLaunchReady.Ready.tail. Rejected
is the handle, current reads it at bb277. The parser has already had
a mutable reborrow. Neither it nor Rest is assumed to preserve contents.
The Hints payload is carried whole, with only requested observed earlier. -/
namespace LinkReference.Equivalence.DriverFinishInvoke
open Aeneas Aeneas.Std Result bald_args DriverFinishParse
open DriverGnuDomain (Domain argv)
open DriverAfterOptions (before)
open DriverParsedState (FrontCalls Ops)
open DriverOptionsFinish (PS Roots)
open DriverPreFinish (Observe Env)
open DriverCommandInit (Reached)
set_option maxHeartbeats 1600000

variable {σ ε D H J R : Type} [Foreign σ]
    {I : bald_args_finish.Rest (σ := σ) (Steps D H J)}
    {front : FrontCalls σ} {ops : Ops} {loaded : UInt8}
    {roots : Roots} {error : PS σ → Bool → Bool → Str → ε}
    {obs : Observe σ} {env : Env} {disk : CoreLink.Files}
    {strip : Bool} {line : Slice Str} {n : Usize} {s t final : PS σ}
    {diag : D} {native : bald_native_argv.Parse} {rejected : R} {r : Reached D R}

theorem reached
    (launch : DriverCommandInit.parse_with_diagnostics_inner
      (DriverCommandInit.gnu diag native (some rejected) none .inputs
        (argv strip ["a.o","b.o"])) = some r)
    (domain : Domain disk (argv strip ["a.o","b.o"]))
    (first : BaldStageCommand.First s (before σ))
    (texts : List.Forall₂ CommandWords.Text line.val r.call.input.1)
    (tail : DriverReadyTail.At277 front ops loaded roots error obs env strip
      ["a.o","b.o"] line s n t final)
    (trace : Unit → Result Bool)
    (binding : bald_args_elf.DynamicArgs (σ := σ) → Result (bald_args_elf.DynamicArgs (σ := σ)))
    (external : Option String) (current : R → Option J)
    (hints : H) (requested : H → Option Bool) (quiet : requested hints = none)
    {o : bald_args_finish.Outputs} {inputs : bald_args_state.InputState}
    (calls : Calls I final ⟨diag,.Gnu,hints,some (current rejected)⟩ o inputs) :
    r.call.errors = (diag,[]) ∧ r.call.rejected = some rejected ∧
    r.call.incremental = requested hints ∧ r.call.options.2.2 = .Gnu ∧
    bald_args_pe_gnu.ParserDriver.grammar r.call.options.2.2 = ok r.driver ∧
    r.driver = .Gnu ∧ r.pe = false ∧ r.lld = false ∧
    grammar obs.lldLink final r.call.options.2.2 = ok ⟨true,true,false⟩ ∧
    ∃ out last a,
      bald_args_finish.finish I final gnu
        ⟨r.call.errors.1,r.call.options.2.2,hints,r.call.rejected.map current⟩ = ok (.Ok out,last) ∧
      (borrow external).1 = false ∧
      parse_selected I obs.lldLink trace binding r.call.errors.1 final r.call.options.2.2 hints
        (r.call.rejected.map current) (borrow external).2 = ok (.Ok (.Continue a),last,none) ∧
      Returned final (BaldStageCommand.parts t) out a ∧ a.common.output = o.image ∧
      a.common.inputs = inputs.inputs ∧ a.elf.output_kind = .Executable := by
  have same := Option.some.inj (launch.symm.trans
    (DriverCommandInit.operands diag native (some rejected) none .inputs strip))
  subst r
  obtain ⟨selected,out,last,a,_,eq,_,flags,finished,localSlot,result,fields⟩ :=
    ready domain first texts tail trace binding diag hints (current rejected) external calls
  subst selected
  exact ⟨rfl,rfl,quiet.symm,rfl,rfl,rfl,rfl,rfl,flags,out,last,a,finished,localSlot,result,fields⟩

#print axioms reached
end LinkReference.Equivalence.DriverFinishInvoke
