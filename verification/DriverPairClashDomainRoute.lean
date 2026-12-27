import DriverPairClashDomain
import DriverRouteEvidenceWitness

/-! A complete failure path in the driver table. Selection, binding and
keep-all succeed. The first failure is the undefined check. -/
namespace LinkReference.Equivalence.DriverGnuDomain.MissingPair.Direct
open LinkRoutes LinkSchedule DriverRouteEvidence
open DriverWitness (pick follow_within mix)
open DriverRouteEvidence.Witness (args)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def stop : List (Atom Call) :=
  [.call Call.winners true,.call Call.classify true,.call Call.bind true,
   .call Call.keepAll true,.call Call.undefined false]

def finish : List (Atom Call) := [.call Call.comdat true,.call Call.globals true] ++ stop
def body : List (Atom Call) := [.call Call.select true,.call Call.parse true] ++ finish
def trace : List (Atom Call) := .call Call.openInputs true :: body

private theorem seen {r : Bool} : Fits (some r) r := fun _ h => Option.some.inj h.symm

private theorem child {f g : Fn} {n as}
    (path : ⟨[.enter g (some false)],false⟩ ∈ LinkRoutes.table f)
    (run : Within LinkRoutes.table n g false as) :
    Within LinkRoutes.table (n+1) f false as := by
  refine ⟨_,path,rfl,?_⟩
  rw [← List.append_nil as]
  exact .enter seen run .nil

private theorem stopped : Within LinkRoutes.table 10 (.run .off .nothing) false stop := by
  refine ⟨⟨[.fork (.resolve .off) (some true) (.classify .nothing) (some true),
    .enter .bind (some true),did .keepAll,.call Call.undefined (some false)],false⟩,by decide,rfl,?_⟩
  refine .fork (bs := [.call Call.winners true]) (cs := [.call Call.classify true])
    (ds := [.call Call.winners true,.call Call.classify true])
    (as := [.call Call.bind true,.call Call.keepAll true,.call Call.undefined false])
    seen seen (by apply follow_within (pick := pick); decide +kernel)
    (by apply follow_within (pick := pick); decide +kernel) (.left (.right .nil)) ?_
  exact .enter (bs := [.call Call.bind true]) (as := [.call Call.keepAll true,.call Call.undefined false])
    seen (by apply follow_within (pick := pick); decide +kernel) (.call seen (.call seen .nil))

private theorem finished : Within LinkRoutes.table 11 (.finish .off .nothing) false finish := by
  refine ⟨⟨[.fork .comdat (some true) (.beside .off) (some true),
    .enter (.run .off .nothing) (some false)],false⟩,by decide,rfl,?_⟩
  refine .fork (bs := [.call Call.comdat true]) (cs := [.call Call.globals true])
    (ds := [.call Call.comdat true,.call Call.globals true]) (as := stop)
    seen seen (by apply follow_within (pick := pick); decide +kernel)
    (by apply follow_within (pick := pick); decide +kernel) (.left (.right .nil)) ?_
  exact .enter (as := []) (bs := stop) seen stopped .nil

private theorem expanded : Within LinkRoutes.table 12 .expandedRun false body := by
  refine ⟨⟨[.enter .prepare (some true),.enter (.finish .off .nothing) (some false)],false⟩,
    by decide,rfl,?_⟩
  exact .enter (bs := [.call Call.select true,.call Call.parse true]) (as := finish) seen
    (by apply follow_within (pick := pick); decide +kernel)
    (.enter (as := []) (bs := finish) seen finished .nil)

theorem returns : Returns LinkRoutes.table .link false trace := by
  have inner : Within LinkRoutes.table 14 .fullExpanded false body :=
    child (g := .expanded) (by decide) (child (g := .expandedRun) (by decide) expanded)
  have full : Within LinkRoutes.table 15 .full false trace := by
    refine ⟨⟨[did .openInputs,.enter .fullExpanded (some false)],false⟩,by decide,rfl,?_⟩
    exact .call seen (.enter (as := []) (bs := body) seen inner .nil)
  exact ⟨18,child (g := .linkInner) (by decide)
    (child (g := .runFull) (by decide) (child (g := .full) (by decide) full))⟩

theorem faithful (fs xs) : Faithful calls fs xs where
  overlap := by intro x ys raw us d s e b _ _ _ _ _ _ h; cases h
  apart := by
    intro p o a one two three four five _ _ _ h1 h2 h3 h4 h5
    cases h1; cases h2; cases h3; cases h4; cases h5
    simp [LinkRoutes.Apart]

/-- The trace actually runs on the renamed caller. -/
theorem executes : ∃ s, Does calls mix files args (start calls) trace s ∧
    s.objects = some [a,SystemExample.b] ∧ s.binding = some (selected a).binding ∧
    s.live = some (selected a).live ∧ s.checked = none := by
  let opened := {start calls with command := some ((),["a.o","b.o"])}
  let raw := {opened with raw := some [("a.o",first),("b.o",LinkShared.second)]}
  let decoded := {raw with objects := some [a,SystemExample.b]}
  let grouped := {decoded with dropped := some ()}
  let named := {grouped with shards := some offers}
  let state := {named with
    winners := some (selected a).binding, classes := some (), binding := some (selected a).binding,
    live := some (selected a).live}
  refine ⟨state,?_,rfl,rfl,rfl,rfl⟩
  refine .returned (t := opened) rfl (.returned (t := raw) rfl
    (.returned (t := decoded) ?_ (.returned (t := grouped) rfl
      (.returned (t := named) ?_ (replay_sound ?_)))))
  · change some (do
      let us ← [("a.o",first),("b.o",LinkShared.second)].mapM DriverTwicePair.Model.parse
      pure {raw with objects := some us}) = some (some decoded)
    rw [parsed]; rfl
  · change some (some {grouped with shards := some (DriverTwicePair.rows [a,SystemExample.b])}) =
      some (some named)
    rw [offers_eq]
  · let resolved := {named with winners := some (selected a).binding}
    let classified := {resolved with classes := some ()}
    let bound := {classified with binding := some (selected a).binding}
    have ok : act calls mix files args classified .bind = some (some bound) := by
      change some ((if DriverTwicePair.clean (DriverTwicePair.rows [a,SystemExample.b])
        (selected a).binding then some (selected a).binding else none).bind
          fun w => some {classified with binding := some w}) = some (some bound)
      rw [offers_eq]; rfl
    change replay calls mix files args stop named = some state
    have firstSteps : replay calls mix files args stop named =
        replay calls mix files args [.call Call.bind true,.call Call.keepAll true,
          .call Call.undefined false] classified := rfl
    rw [firstSteps,replay,ok]
    dsimp only [classified,resolved,named,grouped,decoded,raw,opened,state,bound]
    kernel_rfl

theorem allRuns {r events s}
    (run : Returns LinkRoutes.table .link r events)
    (does : Does calls mix files args (start calls) events s) :
    r = false :=
  driver checks (faithful _ _) JoinWitness.in_order run does

/-- For the domain-wide contract, the reference walker still needs its
object equation. The trace theorem above is independent of that equation. -/
theorem routedDriver (law : ObjectCase) {bald}
    (runs : DrivesFor calls inv mix Domain bald) :
    bald files args = none :=
  routed (noMembers.mp law) checks (fun fs xs _ _ => faithful fs xs) JoinWitness.in_order runs

#print axioms routedDriver
#print axioms returns
#print axioms executes
#print axioms allRuns
end LinkReference.Equivalence.DriverGnuDomain.MissingPair.Direct
