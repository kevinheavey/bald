import DriverFrontRootNative
import DriverFrontRootGNU
import DriverFrontJoined

/-! One cut, one call frame and one full start result. The concrete
reader uses CommandDriver.world. Its four default observations are
recovered from the very state that the joined front used. -/
namespace LinkReference.Equivalence.DriverFrontRoot
open Aeneas Aeneas.Std Result
open DriverNativeArgv (Word Cut)
open DriverCommandInit (Reached)
open DriverOptionsFinish (PS)
open DriverParsedState (afterRead frontWith FrontCalls Ops trace resumed)
open DriverFirstState (Returns leaves)
open DriverProductionRoot DriverPositiveExample
open DriverCommandRoot (source quiet)
open bald_output_apply_types.bald_input_origin (Origin)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {τ D R : Type} [bald_args_types.Foreign τ]

structure Arrival (strip : Bool) (word : Word) (diag : D) (banner : Option String)
    (rejected : R) (c : Cut D R) (r : Reached D R) (s : PS Unit) (n : Usize)
    (t : PS Unit) : Prop where
  start : Launch (τ := τ) strip word diag banner rejected c r
  joined : DriverFrontJoined.Joined strip s n t
  defaults : Returns (leaves s)
  before : prepared (σ := Unit) r = ok (some DriverParseFrontRead.before)
  symbols : ∀ {σ : Type} [bald_args_parser.Foreign σ] [bald_args_parser.Calls σ],
    bald_args_parser.bald_args_script_files.symbols.before_symbols (σ := σ) none c.argv = ok c.argv
  ambiguous : DriverParseFront.BeforeAmbiguous c.argv c.argv
  read : Read joined.first strip c.argv n t
  after : ∀ (front : FrontCalls Unit) (ops : Ops) (loaded : UInt8),
    afterRead (frontWith front) ops .gnu r.lld loaded r.call.input.1 n.val t =
      .continued (trace loaded) (resumed t)

theorem arrive (strip : Bool) (word : Word) (diag : D) (banner : Option String) (rejected : R) :
    ∃ c r s n t, Arrival (τ := τ) strip word diag banner rejected c r s n t := by
  obtain ⟨c,r,h⟩ := launch (τ := τ) strip word diag banner rejected
  obtain ⟨s,n,t,j⟩ := DriverFrontJoined.joined strip
  refine ⟨c,r,s,n,t,h,j,DriverFirstState.stored j.first.fresh,h.before,?_,?_,?_,?_⟩
  · intro σ inst calls
    rw [h.slice]
    exact j.symbols
  · rw [h.slice]; exact j.ambiguous
  · apply fromStart j.first j.domain
    · rw [h.slice]; exact j.words
    · rw [h.slice]; exact j.ran
  · intro f o l
    rw [h.input,h.lld]
    exact j.afterRead f o l

variable {strip : Bool} {word : Word} {diag : D} {banner : Option String} {rejected : R}
  {c : Cut D R} {r : Reached D R} {s t : PS Unit} {n : Usize}

/-- Reuse the very operands of the reached call. No parser result on
any other file, position or configuration is required. -/
theorem Arrival.objects {ρ : Type} [bald_output_apply_types.Foreign ρ] {i : BaldStage.Inner}
    (h : Arrival (τ := τ) strip word diag banner rejected c r s n t)
    (parse : Bald.Settings → Nat → String → ByteArray → Option (Bald.Object ρ))
    (origin : Nat → Origin → Origin) (tail : LinkRoutes.Calls (Bald.Types i ρ))
    {a b : Bald.Object ρ}
    (caller : parse (output strip t) 0 "a.o" PC.first = some a)
    (callee : parse (output strip t) 1 "b.o" LinkShared.second = some b) :
    let src := source (quiet (driver h.joined.first)) parse origin
    src.command PC.files r.call.input.1 = some (output strip t,names) ∧
    LinkRoutes.Ideal.objects (Bald.production src tail) PC.files r.call.input.1 =
      some [Bald.stamp origin 0 a,Bald.stamp origin 1 b] := by
  obtain ⟨cmd,objs,_⟩ := h.read.stamped parse origin tail caller callee
  rw [h.start.input]
  exact ⟨cmd,objs⟩

/-- At an arbitrary Args interpretation only the four default calls
remain. Use the reader on the cut itself. -/
theorem Launch.fromLeaves {σ : Type} [bald_args.Foreign σ]
    (h : Launch (τ := τ) strip word diag banner rejected c r)
    {v : DriverFirstState.Leaves σ} (calls : Returns v) :
    ∃ (u : PS σ) (k : Usize) (z : PS σ) (first : BaldStageCommand.First u (DriverAfterOptions.before σ)),
      leaves u = v ∧ prepared (σ := σ) r = ok (some (DriverAfterOptions.before σ)) ∧
      Read first strip c.argv k z := by
  obtain ⟨u,first,same⟩ := DriverFirstState.first (w := DriverAfterOptions.before σ)
    calls ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have texts := h.text
  rw [h.input] at texts
  have dom := DriverParseFrontRead.domain strip
  obtain ⟨_,⟨k,z,ran,_⟩,_⟩ := DriverProductionCommand.consume dom texts first
  exact ⟨u,k,z,first,same,h.before,fromStart first dom texts ran⟩

/-- Any such instantiation in the joined world gives the identical
default state, count and entire parse result. -/
theorem Arrival.unique (h : Arrival (τ := τ) strip word diag banner rejected c r s n t)
    {u z : PS Unit} {k : Usize}
    {first : BaldStageCommand.First u (DriverAfterOptions.before Unit)}
    (other : Read first strip c.argv k z) : u = s ∧ k = n ∧ z = t := by
  have eq := CommandSteps.of_ok (first.fresh.symm.trans h.joined.first.fresh)
  subst u
  have same := CommandSteps.of_ok (other.ran.symm.trans h.read.ran)
  exact ⟨rfl,congrArg Prod.fst same,congrArg Prod.snd same⟩

/-- Reduce the whole entrance to just the two external observations,
including refusal at either worker. In particular the only origin
queries in a successful result use 0 and 1 on those returned files. -/
theorem Arrival.eager {ρ : Type} [bald_output_apply_types.Foreign ρ] {i : BaldStage.Inner}
    (h : Arrival (τ := τ) strip word diag banner rejected c r s n t)
    (parse : Bald.Settings → Nat → String → ByteArray → Option (Bald.Object ρ))
    (origin : Nat → Origin → Origin) (tail : LinkRoutes.Calls (Bald.Types i ρ)) :
    let src := source (quiet (driver h.joined.first)) parse origin
    src.command PC.files r.call.input.1 = some (output strip t,names) ∧
    LinkRoutes.Ideal.objects (Bald.production src tail) PC.files r.call.input.1 =
      (do
        let a ← parse (output strip t) 0 "a.o" PC.first
        let b ← parse (output strip t) 1 "b.o" LinkShared.second
        return [Bald.stamp origin 0 a,Bald.stamp origin 1 b]) := by
  intro src
  have cmd : src.command PC.files r.call.input.1 = some (output strip t,names) := by
    rw [h.start.input]; exact h.read.root
  refine ⟨cmd,?_⟩
  have necessary {os} (made : LinkRoutes.Ideal.objects (Bald.production src tail)
      PC.files r.call.input.1 = some os) :
      ∃ a b, parse (output strip t) 0 "a.o" PC.first = some a ∧
        parse (output strip t) 1 "b.o" LinkShared.second = some b := by
    have rows := (Bald.atObject (i := i) (tail := tail) cmd made).2
    obtain ⟨x,a,dx,pa,_⟩ := rows 0 (by decide)
    obtain ⟨y,b,dy,pb,_⟩ := rows 1 (by decide)
    have ex : PC.first = x := Option.some.inj dx
    have ey : LinkShared.second = y := Option.some.inj dy
    subst x y
    exact ⟨a,b,pa,pb⟩
  cases left : parse (output strip t) 0 "a.o" PC.first with
  | none =>
    cases made : LinkRoutes.Ideal.objects (Bald.production src tail) PC.files r.call.input.1 with
    | none => rfl
    | some os =>
      obtain ⟨_,_,bad,_⟩ := necessary made
      rw [left] at bad
      contradiction
  | some a =>
    cases right : parse (output strip t) 1 "b.o" LinkShared.second with
    | some b => exact (h.objects parse origin tail left right).2
    | none =>
      cases made : LinkRoutes.Ideal.objects (Bald.production src tail) PC.files r.call.input.1 with
      | none => rfl
      | some os =>
        obtain ⟨_,_,_,bad⟩ := necessary made
        rw [right] at bad
        contradiction

/-- The reached call supplies the program name and driver flags.
The link environment here is the bare program with no parent or
COLLECT_GCC. The reply has no unknown options. -/
theorem Arrival.finish {δ : Type}
    (h : Arrival (τ := τ) strip word diag banner rejected c r s n t)
    (front : FrontCalls Unit) (ops : Ops) (loaded : UInt8) (roots : DriverOptionsFinish.Roots)
    (error : PS Unit → Bool → Bool → Str → δ) :
    DriverPostOptions.through front ops loaded roots error r.call.input.1 c.argv s =
      ok (some (.Ok (),DriverOptionsFinish.written (resumed t))) ∧
    DriverAfterOptions.afterOptions (resumed t) 0 r.elfSyntax r.pe r.lld c.named
      (r.call.input.2.2.getD "") false c.emulation.isSome false =
        .call (resumed t) r.pe c.linking ∧
    DriverOptionsFinish.finishOptions roots error (resumed t) r.pe c.linking =
      ok (.Ok (),DriverOptionsFinish.written (resumed t)) := by
  have post := h.read.delivered front ops loaded roots error
  rw [h.start.input,h.start.syntaxFlag,h.start.pe,h.start.lld,h.start.linking]
  refine ⟨post.run,?_,post.finish⟩
  have edge := post.call
  rw [DriverAfterOptions.query] at edge
  rw [h.start.cut]
  exact CommandSteps.of_ok edge

#print axioms arrive
#print axioms Arrival.finish
#print axioms Arrival.eager
#print axioms Arrival.objects
#print axioms Launch.fromLeaves
#print axioms Arrival.unique
end LinkReference.Equivalence.DriverFrontRoot
