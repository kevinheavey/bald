import DriverLaunchReady

namespace DriverLaunchReady
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence DriverFrontRoot
open DriverNativeArgv (Word Cut)
open DriverCommandInit (Reached)
open DriverOptionsFinish (PS Roots)
open DriverParsedState (FrontCalls Ops resumed)
open DriverAfterOptions (before afterOptions)
open DriverPreFinish (Env Reaches)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

section
variable {τ D R ε : Type} [bald_args_types.Foreign τ]
  {strip : Bool} {word : Word} {diag : D} {banner : Option String} {rejected : R}
  {c : Cut D R} {r : Reached D R} {s t : PS Unit} {n : Usize}
  {front : FrontCalls Unit} {ops : Ops} {loaded : UInt8} {roots : Roots}
  {error : PS Unit → Bool → Bool → Str → ε} {env : Env}

/-- No other tuple or BALD_INCREMENTAL observation can be inserted
into this particular native call and still reach the quiet bb277. -/
theorem exactReady
    (h : Ready (τ := τ) front ops loaded roots error strip word diag banner rejected c r s n t env)
    {u z : PS Unit} {k : Usize} (other : read c r = ok (some (u,k,z))) :
    env = none ∧ u = s ∧ k = n ∧ z = t := by
  have same := Option.some.inj (CommandSteps.of_ok (other.symm.trans h.started.beginCall))
  obtain ⟨rfl,pair⟩ := Prod.mk.inj same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  have absent := (compatible h.started env).mp h.hint
  rcases (h.tail.direct.exact.mp h.tail.reached).1 with a | a | a
  · exact ⟨a,rfl,rfl,rfl⟩
  · exact absurd a absent.1
  · exact absurd a absent.2

/-- The changed native count passes Quiet. It cannot have arisen
from this launch. At the continuation guard, changing the same
count on the actual returned state takes the bb90 exit. -/
theorem changed
    (h : Started (τ := τ) strip word diag banner rejected c r s n t) :
    let wrong := {r with call.native.consumed := 1#usize}
    let w := {before Unit with native_argv.consumed := 1#usize}
    let u := {resumed t with input.native_argv.consumed := 1#usize}
    prepared (σ := Unit) wrong = ok (some w) ∧ BaldStageCommand.Quiet w ∧
    ¬ Launch (τ := τ) strip word diag banner rejected c wrong ∧
    afterOptions u 0 r.elfSyntax r.pe r.lld c.named
      (r.call.input.2.2.getD "") false c.emulation.isSome false = .outside 90 := by
  intro wrong w u
  have a := h.arrival
  refine ⟨?_,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · have flags : DriverParseFront.flags (DriverNativeInit.frontParser wrong.call.options.2.2) =
        ok (false,false,true) := a.start.flags
    rw [prepared,flags,bind_ok]
    unfold wrong
    rw [frame a.start]
    rfl
  · intro bad
    have eq := congrArg (fun x : Reached D R => x.call.native.consumed.val) (frame bad)
    exact Nat.one_ne_zero (show 1 = 0 from eq)
  · have tokens : t.input.native_argv.tokens.val = [] := h.quiet.tokens
    have mach : t.macho.ld64_syntax = false := a.joined.scannedState.elf.1
    simp [afterOptions,u,resumed,tokens,mach]

end

local instance : bald_args_types.Foreign Unit where
  function0 _ := fail .panic
  function1 _ _ := fail .panic
  function2 _ := fail .panic
  function3 _ _ := fail .panic
  function4 _ _ := fail .panic

/-- Both strip choices. Even with hostile native callbacks, one
launch suffices for the absent and malformed environment controls. -/
theorem possible {ε : Type} (front : FrontCalls Unit) (ops : Ops) (loaded : UInt8)
    (roots : Roots) (error : PS Unit → Bool → Bool → Str → ε) (strip : Bool) :
    let word : Word := fun p _ => (toStr "-m",p)
    ∃ (c : Cut Nat Nat) (r : Reached Nat Nat) (s : PS Unit) (n : Usize) (t : PS Unit),
      Ready (τ := Unit) front ops loaded roots error strip word 7 (some "banner") 12 c r s n t none ∧
      Mir.linkHint (some [50]) c.named false = some (r.call.incremental,c.defaultPe) ∧
      DriverReadyTail.observe front ops loaded roots error obs (some [50]) r.call.input.1 c.argv s =
        ok (some (.Ok (),finalState t,some (.error .incremental))) ∧
      ¬ ∃ u, Reaches obs (finalState t) (some [50]) u := by
  intro word
  obtain ⟨c,r,s,n,t,h⟩ := pc32 (τ := Unit) front ops loaded roots error strip word
    (7 : Nat) (some "banner") (12 : Nat)
  obtain ⟨_,hint,_,bad⟩ := malformed front ops loaded roots error h.started.arrival
    (env := some [50]) (by unfold valid; decide)
  exact ⟨c,r,s,n,t,h,hint,bad⟩

#guard Mir.linkHint none true false == some (none,false)
#guard Mir.linkHint (some [48]) true false == some (some false,false)
#guard Mir.linkHint (some [49]) true false == some (some true,false)
#guard Mir.linkHint (some [50]) true false == some (none,false)
#guard Mir.linkHint none true true == some (none,true)
#guard Mir.linkHint none false true == some (none,false)

#print axioms exactReady
#print axioms changed
#print axioms possible
end DriverLaunchReady
