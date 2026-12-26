import DriverPairRefuseTrace
import DriverTwicePairModel
import DriverWitness
import DriverRouteEvidence

/-! Direct regular inputs in the pair model. The reference proves the
clash separately. The schedule checks MIR table membership, not that
the Rust implementation supplies these stage functions. -/
namespace LinkReference.Equivalence.DriverPairRefuseTrace
open LinkRoutes LinkSchedule DriverGnuDomain DriverGnuDomain.Clash
open DriverRouteEvidence.Witness (args o1)
open DriverTwicePair DriverTwicePair.Model
open DriverPositiveExample
open SystemExample (b)
open LinkShared (second)
open DriverWitness (passes mix)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem pair (allow : Bool) :
    Prepared (stages allow) files args () ["a.o","b.o"]
      [("a.o",second),("b.o",second)] [a,b] () (rows [a,b]) :=
  ⟨rfl,rfl,Model.parsed allow,rfl,rfl⟩

private theorem strict_bind :
    (stages o1.multiple).bind () [a,b] () (walk o1.multiple (rows [a,b])) = none := by
  change (if clean (rows [a,b]) (walk o1.multiple (rows [a,b])) then
    some (walk o1.multiple (rows [a,b])) else none) = none
  rw [DriverTwicePair.observed,ordinary.2.2.2.2]
  rfl

/-- The original first winner survives the collision. The attempted
bind fails with all arguments present, leaving that winner observable. -/
theorem duplicate (writer : Nat → List Stores → ByteArray) :
    Domain files args ∧ ClashesFor inv files args ∧ referenceFor inv files args = none ∧
    Returns table .link false trace ∧ Atom.foreign ∉ trace ∧
    (driven (stages o1.multiple)).link files args = none ∧
    ∃ s, Does (stages o1.multiple) writer files args (start (stages o1.multiple)) prefixCalls s ∧
      s.objects = some [a,b] ∧
      s.winners.map (fun w => w "f") = some ⟨.strong,some (0,1),true⟩ ∧
      act (stages o1.multiple) writer files args s .bind = some none ∧
      Does (stages o1.multiple) writer files args (start (stages o1.multiple)) trace s ∧
      s.binding = none ∧ s.out = none := by
  have h := pair o1.multiple
  obtain ⟨run,output⟩ := h.failure writer (k := ()) rfl strict_bind
  obtain ⟨dom,clash,refused,_⟩ := DriverTwicePair.witness
  refine ⟨dom,clash,refused,returns,local_failure.1,
    (driven_link _ _ _).trans output,_,h.execute writer rfl,rfl,?_,?_,run,rfl,rfl⟩
  · exact congrArg some collision
  · exact bind_failed writer strict_bind

theorem no_false_success {writer : Nat → List Stores → ByteArray}
    {as : List (Atom Call)} {t : State types.types}
    (run : Does (stages o1.multiple) writer files args (start (stages o1.multiple)) as t) :
    t.binding = none ∧ t.out = none ∧ ¬ Returns table .link true as :=
  (pair o1.multiple).no_success writer strict_bind run

private theorem successful {T : Types} {c : Calls T} {fs : T.Files} {argv : T.Args}
    {x : T.Settings} {xs : T.Inputs} {raw : List T.Raw} {us : List T.Object}
    {d : T.Dropped} {g : T.Shards} {k : T.Classes} {b : T.Binding}
    (h : Prepared c fs argv x xs raw us d g)
    (bound : c.bind x us d (c.winners x us d g) = some b)
    (off : c.collects x = false) :
    Stage.inputs c fs argv = some ⟨x,us,b,c.kept d⟩ ∧
    act c mix fs argv (ready c x xs raw us d g k) .bind =
      some (some { ready c x xs raw us d g k with binding := some b }) := by
  constructor
  · simp [Stage.inputs,Stage.bind,Stage.live,h.opened,h.selected,h.parsed,h.dropped,
      h.globals,bound,off]
  · simp [act,ready,bound]

/-- The inert suffix emits zero bytes. This is a control for the same
model's ability to return success, not an executable ELF image. -/
private theorem accepted {allow : Bool} {fs : CoreLink.Files}
    {raw : List (String × ByteArray)} {us : List SystemLink.ObjectFile}
    (h : Prepared (stages allow) fs args () ["a.o","b.o"] raw us () (rows us))
    (bound : (stages allow).bind () us () (walk allow (rows us)) = some (walk allow (rows us))) :
    (driven (stages allow)).link fs args = some ByteArray.empty ∧
    ∃ s, Does (stages allow) mix fs args (start (stages allow)) passes s ∧
      s.binding = some (walk allow (rows us)) ∧ s.out = some ByteArray.empty := by
  obtain ⟨inputs,step⟩ := successful (k := ()) h bound rfl
  constructor
  · rw [driven_link]
    unfold Stage.link
    rw [inputs]
    rfl
  · let s := ready (stages allow) () ["a.o","b.o"] raw us () (rows us) ()
    let t := { s with binding := some (walk allow (rows us)) }
    have rest : ∃ u, DriverRouteEvidence.replay (stages allow) mix fs args (passes.drop 8) t =
        some u ∧ u.binding = some (walk allow (rows us)) ∧ u.out = some ByteArray.empty :=
      ⟨_,rfl,rfl,rfl⟩
    obtain ⟨u,done,binding,out⟩ := rest
    exact ⟨u,append mix (as := prefixCalls) (bs := .call .bind true :: passes.drop 8)
      (h.execute mix (k := ()) rfl)
      (.returned step (DriverRouteEvidence.replay_sound done)),binding,out⟩

def Succeeds (allow : Bool) (fs : CoreLink.Files) (us : List SystemLink.ObjectFile) : Prop :=
  (driven (stages allow)).link fs args = some ByteArray.empty ∧
  ∃ s, Does (stages allow) mix fs args (start (stages allow)) passes s ∧
    s.binding = some (walk allow (rows us)) ∧ s.out = some ByteArray.empty

/-- Switch only the duplicate policy, then keep strict binding and
change only the first input to the PC32 caller. -/
theorem controls :
    Returns table .link true passes ∧
    passes.take 8 = prefixCalls ++ [.call .bind true] ∧
    Succeeds true files [a,b] ∧ Succeeds o1.multiple PC.files [PC.a,b] := by
  refine ⟨DriverWitness.returns,rfl,accepted (pair true) ?_,?_⟩
  · change (if clean (rows [a,b]) (walk true (rows [a,b])) then
      some (walk true (rows [a,b])) else none) = some (walk true (rows [a,b]))
    rw [DriverTwicePair.observed]
    rfl
  · have h : Prepared (stages o1.multiple) PC.files args () ["a.o","b.o"]
        [("a.o",PC.first),("b.o",second)] [PC.a,b] () (rows [PC.a,b]) :=
      ⟨rfl,rfl,pc_parsed,rfl,rfl⟩
    apply accepted h
    change (if clean (rows [PC.a,b]) (walk o1.multiple (rows [PC.a,b])) then
      some (walk o1.multiple (rows [PC.a,b])) else none) =
        some (walk o1.multiple (rows [PC.a,b]))
    rw [callerRows,ordinary.2.2.2.2]
    rfl

#print axioms duplicate
#print axioms no_false_success
#print axioms controls
end LinkReference.Equivalence.DriverPairRefuseTrace
