import DriverLaunchReadyDefaults
import DriverFrontRoot
import DriverFirstPost

/-! Recover the full parser argument tuple from the *reached* link
call. Tie the concrete reader to prepared and the translated default,
including the count, the complete state, and the four retained leaves. -/
namespace DriverLaunchReady
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence DriverFrontRoot DriverGnuDomain
open DriverNativeArgv (Word Cut)
open DriverCommandInit (Reached)
open DriverFirstState (leaves)
open DriverAfterOptions (before)
open DriverOptionsFinish (PS written)
open DriverParsedState (resumed)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable {τ D R : Type} [bald_args_types.Foreign τ]
  {strip : Bool} {word : Word} {diag : D} {banner : Option String} {rejected : R}
  {c : Cut D R} {r : Reached D R} {s t : PS Unit} {n : Usize}

/-- No fresh existential for the seven arguments. This also pins the
driver and incremental hint which are not in Ready. -/
theorem frame (h : Launch (τ := τ) strip word diag banner rejected c r) :
    r = ⟨false,false,.Gnu,false,false,none,false,
      ⟨(diag,[]),(none,DriverCommandInit.Slash.defaults,.Gnu),DriverSelectedCall.plain,
        none,none,some rejected,(argv strip names,.options,some "ld.bfd")⟩⟩ := by
  have hit := h.reached
  rw [h.cut] at hit
  exact Option.some.inj (hit.symm.trans
    (DriverCommandInit.operands diag DriverSelectedCall.plain (some rejected) none .inputs strip))

/-- Compose existing calls, preserving failures and unsupported preparations. -/
def read (c : Cut D R) (r : Reached D R) :
    Result (Option (PS Unit × Usize × PS Unit)) := do
  let p ← prepared (σ := Unit) r
  match p with
  | none => ok none
  | some w =>
    let s ← bald_args.bald_args_state.ParseState.Insts.CoreDefaultDefault.default
    let (n,t) ← bald_args.bald_args_plain.words.start s w c.argv
    ok (some (s,n,t))

structure Started (strip : Bool) (word : Word) (diag : D) (banner : Option String)
    (rejected : R) (c : Cut D R) (r : Reached D R) (s : PS Unit) (n : Usize) (t : PS Unit) : Prop where
  arrival : Arrival (τ := τ) strip word diag banner rejected c r s n t
  driver : r.driver = .Gnu
  selected : r.call.options.2.2 = .Gnu
  hint : r.call.incremental = none
  native : r.call.native = DriverSelectedCall.plain
  remap : r.call.scriptRemap = none
  flags : DriverProductionCommand.flags r.driver .Other c.named false =
    ok (r.lld,r.driver matches .Gnu)
  beginCall : read c r = ok (some (s,n,t))
  invoked : DriverProductionCommand.invoke s c.argv = ok (n,t)
  quiet : DriverAfterOptions.QuietTail (BaldStageCommand.parts t)
  initial : measured = some (leaves s,obs)
  retained : measured = some (leaves (written (resumed t)),obs)
  bits : DriverReadyTail.Defaults obs (leaves s)

theorem start (h : Arrival (τ := τ) strip word diag banner rejected c r s n t) :
    Started (τ := τ) strip word diag banner rejected c r s n t := by
  obtain ⟨calls,actual,bits⟩ := defaults h.joined.first.fresh
  obtain ⟨u,k,z,first,_,prep,reader⟩ := h.start.fromLeaves calls
  obtain ⟨rfl,rfl,rfl⟩ := h.unique reader
  have invoked := h.joined.invoked
  rw [← h.start.slice] at invoked
  have texts := h.start.text
  rw [h.start.input] at texts
  have q := (DriverAfterOptions.readQuiet h.joined.domain first.fresh texts invoked).2.2
  have same := DriverFirstPost.retained h.joined.domain first texts reader.ran
  have post : leaves (written (resumed z)) = leaves u := same
  refine ⟨h,?_,?_,?_,?_,?_,?_,?_,invoked,q,actual,by rw [post]; exact actual,bits⟩
  · rw [frame h.start]
  · rw [frame h.start]
  · rw [frame h.start]
  · rw [frame h.start]
  · rw [frame h.start]
  · rw [frame h.start,h.start.cut]
    exact (DriverProductionCommand.selected h.joined.domain).2
  · simp only [read,prep,first.fresh,reader.ran,bind_ok]
    rfl

#print axioms frame
#print axioms start
end DriverLaunchReady
