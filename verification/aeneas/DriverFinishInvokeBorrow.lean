import DriverFinishInvoke
import DriverFinishInvokeSlotsMir

/-! Linking with the same GNU selection as the front and the same
command as the word reader. DriverFinishInvokeSlots supplies the slot
chosen before the quiet short_version. Its first coordinate is true
only for a borrow of the caller's link banner. -/
namespace LinkReference.Equivalence.DriverFinishInvoke
open Aeneas Aeneas.Std Result bald_args
open CommandOptions DriverFinishParse DriverGnuDomain
open DriverPreFinish (Observe Direct Reaches Env State)

theorem discarded (external : Option String) : borrow external = (false,none) := rfl

variable {σ D H J : Type} [Foreign σ] {obs : Observe σ} {s : State σ}
    {b : Bald σ} {strip : Bool} {paths : List String} {env : Env}
    {I : bald_args_finish.Rest (σ := σ) (Steps D H J)}
    {disk : CoreLink.Files}

/-- For a producer carrying ICF from the reader, the command excludes
SafeThunks. Unlike ICF, an invalid build-id style and a disabled one have
the same reference observation, so the invalid case remains explicit. -/
theorem fromReader (driver : CommandClaim.Driver σ) (domain : Domain disk (argv strip paths))
    {dirs} (read : CommandClaim.Took driver disk (argv strip paths) b dirs)
    (d : Direct obs s) (ready : CommandEnd.Ready s b)
    (envOK : env = none ∨ env = some [48] ∨ env = some [49])
    (icf : s.common.icf = b.common.icf)
    (valid : ∀ e, b.layout.build_id ≠ .Invalid e)
    (trace : Unit → Result Bool)
    (binding : bald_args_elf.DynamicArgs (σ := σ) → Result (bald_args_elf.DynamicArgs (σ := σ)))
    (diag : D) (hints : H) (slot : Option J) (external : Option String)
    {o : bald_args_finish.Outputs} {inputs : bald_args_state.InputState}
    (calls : Calls I s ⟨diag,.Gnu,hints,some slot⟩ o inputs) :
    ∃ selected t out last a,
      bald_args_pe_gnu.ParserDriver.of .Gnu .Other true false = ok selected ∧
      selected = .Gnu ∧ Reaches obs s env t ∧ t = s ∧
      grammar obs.lldLink t selected = ok ⟨true,true,false⟩ ∧
      bald_args_finish.finish I t gnu ⟨diag,selected,hints,some slot⟩ = ok (.Ok out,last) ∧
      (borrow external).1 = false ∧
      parse_selected I obs.lldLink trace binding diag t selected hints (some slot)
        (borrow external).2 = ok (.Ok (.Continue a),last,none) ∧
      Returned t b out a ∧ a.common.output = o.image ∧ a.common.inputs = inputs.inputs ∧
      a.elf.output_kind = .Executable := by
  obtain ⟨_,took,c,_⟩ := DriverProductionCommand.read driver domain
  obtain ⟨rfl,_⟩ := read.unique took
  have ordinary : s.common.icf ≠ .SafeThunks := by
    rw [icf]
    exact (defaults c ready).2.2.2.1
  obtain ⟨t,out,last,reached,same,_,_,flags,finished,result,fields⟩ :=
    preFinish trace binding diag hints slot d ready envOK c ordinary (by rw [ready.build]; exact valid) calls
  rw [discarded]
  exact ⟨.Gnu,t,out,last,command out none,selection.1,rfl,reached,same,flags,finished,rfl,result,fields⟩

#print axioms discarded
#print axioms fromReader
end LinkReference.Equivalence.DriverFinishInvoke
