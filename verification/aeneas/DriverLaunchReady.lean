import DriverLaunchReadyFrame
import DriverLaunchReadyHintMir

/-! Bare ld.bfd on the PC32 pair. Use the measured BALD_INCREMENTAL
bytes twice, for hints() and the later check_incremental. As in Launch,
LDEMULATION is absent, there is no COLLECT_GCC, parent directory or
COFF frontend, and we stop at entry to bb277. -/
namespace DriverLaunchReady
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence DriverFrontRoot
open DriverNativeArgv (Word Cut)
open DriverCommandInit (Reached)
open DriverOptionsFinish (PS Roots written finishOptions)
open DriverParsedState (FrontCalls Ops resumed)
open DriverPreFinish (Env Reaches)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def valid (env : Env) : Prop := env = none ∨ env = some [48] ∨ env = some [49]

/-- An invalid setting does not give the reader an incremental request.
The error is still visible at the later check. -/
theorem badHint {env : Env} (bad : ¬ valid env) (named : Bool) :
    Mir.linkHint env named false = some (none,false) ∧
    DriverPreFinish.incremental false env = some true := by
  have policy := DriverPreFinish.policy false env
  unfold valid at bad
  simp only [Bool.false_eq_true,false_or,ite_eq_right bad] at policy
  have failed : DriverPreFinish.envSwitch env = some true := by
    cases h : DriverPreFinish.envSwitch env with
    | none => simp [DriverPreFinish.incremental,h] at policy
    | some b => cases b <;> simp [DriverPreFinish.incremental,h] at policy ⊢
  exact ⟨by cases named <;> simp [Mir.linkHint,failed],policy⟩

variable {τ D R ε : Type} [bald_args_types.Foreign τ]
  {strip : Bool} {word : Word} {diag : D} {banner : Option String} {rejected : R}
  {c : Cut D R} {r : Reached D R} {s t : PS Unit} {n : Usize}
  (front : FrontCalls Unit) (ops : Ops) (loaded : UInt8) (roots : Roots)
  (error : PS Unit → Bool → Bool → Str → ε)

abbrev finalState (t : PS Unit) := written (resumed t)

/-- The same request and default PE bit must enter both projections.
Both 0 and 1 would supply Some, unlike this launch's None. -/
theorem compatible (h : Started (τ := τ) strip word diag banner rejected c r s n t)
    (env : Env) :
    Mir.linkHint env c.named false = some (r.call.incremental,c.defaultPe) ↔
      env ≠ some [48] ∧ env ≠ some [49] := by
  rw [h.hint,h.arrival.start.cut]
  change Mir.linkHint env true false = some (none,false) ↔ _
  by_cases good : valid env
  · rcases good with rfl | rfl | rfl <;> decide +kernel
  · have fail := (badHint good true).1
    exact ⟨fun _ => ⟨fun e => good (.inr (.inl e)),fun e => good (.inr (.inr e))⟩,fun _ => fail⟩

/-- One state tuple for the continuation. The selected parser, hint,
driver, flags, diagnostics and rejection slot belong to this exact r.
The final state is determined by t and is not a separate witness. -/
structure Ready (strip : Bool) (word : Word) (diag : D) (banner : Option String)
    (rejected : R) (c : Cut D R) (r : Reached D R) (s : PS Unit) (n : Usize)
    (t : PS Unit) (env : Env) : Prop where
  started : Started (τ := τ) strip word diag banner rejected c r s n t
  hint : Mir.linkHint env c.named false = some (r.call.incremental,c.defaultPe)
  call : DriverAfterOptions.afterOptions (resumed t) r.call.errors.2.length r.elfSyntax
    r.pe r.lld c.named (r.call.input.2.2.getD "") false c.emulation.isSome false =
    .call (resumed t) r.pe c.linking
  finish : finishOptions roots error (resumed t) r.pe c.linking = ok (.Ok (),finalState t)
  tail : DriverReadyTail.At277 front ops loaded roots error obs env strip names c.argv s n t (finalState t)
  run : (bald_args.bald_args_state.ParseState.Insts.CoreDefaultDefault.default >>= fun initial =>
    DriverReadyTail.observe front ops loaded roots error obs env r.call.input.1 c.argv initial) =
      ok (some (.Ok (),finalState t,some (.next (DriverPreFinish.project obs (finalState t)))))

/-- Live operands available *before* search_dirs. Hints is projected
at requested only. The other fields are not in CommandInit.Call. -/
theorem Ready.inputs {front : FrontCalls Unit} {ops : Ops} {loaded : UInt8} {roots : Roots}
    {error : PS Unit → Bool → Bool → Str → ε} {env : Env}
    (h : Ready (τ := τ) front ops loaded roots error strip word diag banner rejected c r s n t env) :
    r.call.errors = (diag,[]) ∧ r.call.options.2.2 = .Gnu ∧ r.driver = .Gnu ∧
    r.call.incremental = none ∧ r.call.rejected = some rejected ∧
    (∀ named, Mir.linkHint env named false = some (r.call.incremental,c.defaultPe)) ∧
    (finalState t).common.print_version = false ∧
    DriverReadyTail.At277 front ops loaded roots error obs env strip names c.argv s n t (finalState t) := by
  have a := h.started
  refine ⟨a.arrival.start.errors,a.selected,a.driver,a.hint,a.arrival.start.rejectSlot,?_,h.tail.version,h.tail⟩
  intro named
  have same : Mir.linkHint env named false = Mir.linkHint env c.named false := by
    simp [Mir.linkHint]
  exact same.trans h.hint

theorem fromArrival (h : Arrival (τ := τ) strip word diag banner rejected c r s n t) :
    Ready (τ := τ) front ops loaded roots error strip word diag banner rejected c r s n t none := by
  have input := start h
  obtain ⟨_,call,done_⟩ := h.finish front ops loaded roots error
  have texts := h.start.text
  rw [h.start.input] at texts
  have tail := DriverReadyTail.fromStart front ops loaded roots error obs none h.joined.domain
    h.joined.first input.bits texts h.read.ran (.inl rfl)
  refine ⟨input,(compatible input none).mpr (by decide),?_,done_,tail,?_⟩
  · rw [h.start.errors]; exact call
  · simp [h.joined.first.fresh,h.start.input]
    exact tail.run

theorem pc32 (strip : Bool) (word : Word) (diag : D) (banner : Option String) (rejected : R) :
    ∃ c r s n t, Ready (τ := τ) front ops loaded roots error strip word diag banner rejected c r s n t none := by
  obtain ⟨c,r,s,n,t,h⟩ := arrive (τ := τ) strip word diag banner rejected
  exact ⟨c,r,s,n,t,fromArrival front ops loaded roots error h⟩

/-- Hold the launch fixed through the reader and successful native
finish. Malformed bytes are suppressed by hints but rejected before
bb277. No second reader result or independent success is supplied. -/
theorem malformed (h : Arrival (τ := τ) strip word diag banner rejected c r s n t)
    {env : Env} (bad : ¬ valid env) :
    Started (τ := τ) strip word diag banner rejected c r s n t ∧
    Mir.linkHint env c.named false = some (r.call.incremental,c.defaultPe) ∧
    finishOptions roots error (resumed t) r.pe c.linking = ok (.Ok (),finalState t) ∧
    DriverReadyTail.observe front ops loaded roots error obs env r.call.input.1 c.argv s =
      ok (some (.Ok (),finalState t,some (.error .incremental))) ∧
    ¬ ∃ u, Reaches obs (finalState t) env u := by
  have input := start h
  refine ⟨input,(compatible input env).mpr ⟨fun e => bad (.inr (.inl e)),fun e => bad (.inr (.inr e))⟩,
    (h.finish front ops loaded roots error).2.2,?_⟩
  have texts := h.start.text
  rw [h.start.input] at texts ⊢
  exact DriverReadyTail.malformed front ops loaded roots error obs env h.joined.domain
    h.joined.first input.bits texts h.read.ran bad

#print axioms badHint
#print axioms compatible
#print axioms Ready.inputs
#print axioms fromArrival
#print axioms pc32
#print axioms malformed
end DriverLaunchReady
