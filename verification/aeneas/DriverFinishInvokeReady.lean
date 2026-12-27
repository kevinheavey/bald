import DriverReadyTail
import DriverFinishInvokeBorrow

/-! Consume DriverReadyTail.At277 directly. With the reader's state
identified, neither a successful finish nor a valid build ID nor a
separate Mach-O frame condition is required. -/
namespace LinkReference.Equivalence.DriverFinishInvoke
open Aeneas Aeneas.Std Result bald_args
open DriverGnuDomain DriverFinishParse CommandOptions
open DriverAfterOptions (before)
open DriverParsedState (FrontCalls Ops)
open DriverOptionsFinish (PS Roots)
open BaldStageCommand (First parts)
open DriverPreFinish (Observe Env)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable {σ ε D H J : Type} [Foreign σ] {disk : CoreLink.Files}
    {strip : Bool} {paths : List String} {line : Slice Str}
    {s t final : PS σ} {n : Usize}
    {front : FrontCalls σ} {ops : Ops} {loaded : UInt8}
    {roots : Roots} {error : PS σ → Bool → Bool → Str → ε}
    {obs : Observe σ} {env : Env}
    {I : bald_args_finish.Rest (σ := σ) (Steps D H J)}

/-- The exact word trace preserves the default disabled choice. The
reference build-id projection alone would also admit an invalid style. -/
theorem readerFields (domain : Domain disk (argv strip paths))
    (first : First s (before σ))
    (texts : List.Forall₂ CommandWords.Text line.val (argv strip paths))
    (h : DriverReadyTail.At277 front ops loaded roots error obs env strip paths line s n t final) :
    Carries (DriverProductionCommand.scanned strip paths) (parts t) ∧
    final.common.icf ≠ .SafeThunks ∧ final.elf_layout.build_id = .Disabled := by
  obtain ⟨_,⟨_,_,eq,_,rfl⟩,c⟩ := DriverProductionCommand.consume domain texts first
  rw [h.delivered.read,ok.injEq] at eq
  cases eq
  refine ⟨c,?_,?_⟩
  · have same : final.common.icf = (parts t).common.icf := by rw [h.delivered.state]; rfl
    rw [same]
    exact (defaults c h.ready).2.2.2.1
  obtain ⟨layout,start,_,_,_,_,disabled,_⟩ :=
    CommandStart.layout (DriverFirstState.stored first.fresh).names
  have initial : s.elf_layout = layout := CommandSteps.of_ok (first.parts.layout.symm.trans start)
  obtain ⟨flag,_,shape⟩ := DriverOptionsFinish.partsAt domain first texts h.delivered.read
  rw [h.delivered.build]
  change (parts t).layout.build_id = .Disabled
  rw [shape]
  cases flag <;> exact (congrArg bald_args_state.ElfLayoutState.build_id initial).trans disabled

/-- The very same state and borrowed slots reach finish. Diagnostics and
hints enter unchanged. Both mutable results are those returned by Rest
and take. No constraint is needed on the external link banner. -/
theorem ready (domain : Domain disk (argv strip paths))
    (first : First s (before σ))
    (texts : List.Forall₂ CommandWords.Text line.val (argv strip paths))
    (h : DriverReadyTail.At277 front ops loaded roots error obs env strip paths line s n t final)
    (trace : Unit → Result Bool)
    (binding : bald_args_elf.DynamicArgs (σ := σ) → Result (bald_args_elf.DynamicArgs (σ := σ)))
    (diag : D) (hints : H) (slot : Option J) (external : Option String)
    {o : bald_args_finish.Outputs} {inputs : bald_args_state.InputState}
    (calls : Calls I final ⟨diag,.Gnu,hints,some slot⟩ o inputs) :
    ∃ selected out last a,
      bald_args_pe_gnu.ParserDriver.of .Gnu .Other true false = ok selected ∧
      selected = .Gnu ∧ bald_args_pe_gnu.ParserDriver.lld_semantics selected = ok false ∧
      grammar obs.lldLink final selected = ok ⟨true,true,false⟩ ∧
      bald_args_finish.finish I final gnu ⟨diag,selected,hints,some slot⟩ = ok (.Ok out,last) ∧
      (borrow external).1 = false ∧
      parse_selected I obs.lldLink trace binding diag final selected hints (some slot)
        (borrow external).2 = ok (.Ok (.Continue a),last,none) ∧
      Returned final (parts t) out a ∧ a.common.output = o.image ∧
      a.common.inputs = inputs.inputs ∧ a.elf.output_kind = .Executable := by
  obtain ⟨c,ordinary,disabled⟩ := readerFields domain first texts h
  obtain ⟨out,last,finished,image,files,kind⟩ :=
    run c h.ready h.direct.mode h.direct.explicit ordinary (by simp [disabled]) calls
  obtain ⟨result,fields⟩ :=
    continued trace binding diag hints slot h.direct h.reached c h.ready ordinary finished
  obtain ⟨_,_,_,lld,flags,_⟩ :=
    at277 trace binding diag hints slot h.direct h.reached selection.2 I none
  rw [discarded]
  exact ⟨.Gnu,out,last,command out none,selection.1,rfl,lld,flags,finished,rfl,result,
    fields,image,files,kind⟩

#print axioms readerFields
#print axioms ready
end LinkReference.Equivalence.DriverFinishInvoke
