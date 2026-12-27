import DriverReachedRoute
import DriverPairRefuseTrace
import DriverPairClashDomainRoute

/-! Check the two early stops against the *restricted* route. A return
in the full table alone would not establish membership here. -/
namespace LinkReference.Equivalence.DriverReachedRoute.Schedules
open LinkRoutes LinkSchedule DriverRouteEvidence
open DriverWitness (pick follow_within passes)

abbrev words := route Witness.clean .settled

private theorem seen {r : Bool} : Fits (some r) r := fun _ h => Option.some.inj h.symm

private theorem lastEnter {n g as} (run : Within words n g false as) :
    Runs (Within words n) [.enter g (some false)] as := by
  rw [← List.append_nil as]
  exact .enter seen run .nil

private theorem child {f g : Fn} {n as}
    (path : ⟨[.enter g (some false)],false⟩ ∈ words f)
    (run : Within words n g false as) :
    Within words (n+1) f false as := ⟨_,path,rfl,lastEnter run⟩

private def pair := [Atom.call Call.winners true,.call .classify true]

private theorem forked {tail : List (Event Call Fn)} {rest : List (Atom Call)}
    (path : ⟨.fork (.resolve .off) (some true) (.classify .nothing) (some true) :: tail,
      false⟩ ∈ words (.run .off .nothing))
    (run : Runs (Within words 9) tail rest) :
    Within words 10 (.run .off .nothing) false (pair ++ rest) := by
  refine ⟨_,path,rfl,?_⟩
  exact .fork (bs := [.call Call.winners true]) (cs := [.call Call.classify true])
    (ds := pair) (as := rest) seen seen
    (by apply follow_within (pick := pick); decide +kernel)
    (by apply follow_within (pick := pick); decide +kernel) (.left (.right .nil)) run

private theorem wrap {stop : List (Atom Call)}
    (failed : Within words 10 (.run .off .nothing) false stop) :
    Returns words .link false
      ([.call Call.openInputs true,.call Call.select true,.call Call.parse true,
        .call Call.comdat true,.call Call.globals true] ++ stop) := by
  let finish := [Atom.call Call.comdat true,.call .globals true] ++ stop
  let body := [Atom.call Call.select true,.call .parse true] ++ finish
  have finished : Within words 11 (.finish .off .nothing) false finish := by
    refine ⟨⟨[.fork .comdat (some true) (.beside .off) (some true),
      .enter (.run .off .nothing) (some false)],false⟩,by decide,rfl,?_⟩
    exact .fork (bs := [.call Call.comdat true]) (cs := [.call Call.globals true])
      (ds := [.call Call.comdat true,.call Call.globals true]) (as := stop)
      seen seen (by apply follow_within (pick := pick); decide +kernel)
      (by apply follow_within (pick := pick); decide +kernel) (.left (.right .nil))
      (lastEnter failed)
  have expanded : Within words 12 .expandedRun false body := by
    refine ⟨⟨[.enter .prepare (some true),.enter (.finish .off .nothing) (some false)],false⟩,
      by decide,rfl,?_⟩
    exact .enter (bs := [.call Call.select true,.call Call.parse true]) (as := finish) seen
      (by apply follow_within (pick := pick); decide +kernel)
      (lastEnter finished)
  have inner : Within words 14 .fullExpanded false body :=
    child (g := .expanded) (by decide) (child (g := .expandedRun) (by decide) expanded)
  have full : Within words 15 .full false (.call Call.openInputs true :: body) := by
    refine ⟨⟨[did .openInputs,.enter .fullExpanded (some false)],false⟩,by decide,rfl,?_⟩
    exact .call seen (lastEnter inner)
  exact ⟨18,child (g := .linkInner) (by decide)
    (child (g := .runFull) (by decide) (child (g := .full) (by decide) full))⟩

theorem duplicate : Returns words .link false DriverPairRefuseTrace.trace := by
  refine wrap (stop := pair ++ [Atom.call Call.bind false]) ?_
  refine forked (rest := [.call Call.bind false]) (tail := [.enter .bind (some false)]) (by decide) ?_
  exact .enter (as := []) (bs := [.call Call.bind false]) seen
    ⟨⟨[.call Call.bind (some false)],false⟩,by decide,rfl,.call seen .nil⟩ .nil

theorem missing : Returns words .link false DriverGnuDomain.MissingPair.Direct.trace := by
  refine wrap (stop := pair ++ [Atom.call Call.bind true,.call Call.keepAll true,.call Call.undefined false]) ?_
  refine forked (rest := [.call Call.bind true,.call Call.keepAll true,.call Call.undefined false])
    (tail := [.enter .bind (some true),did .keepAll,.call Call.undefined (some false)]) (by decide) ?_
  exact .enter (bs := [.call Call.bind true]) (as := [.call Call.keepAll true,.call Call.undefined false])
    seen (by apply follow_within (pick := pick); decide +kernel) (.call seen (.call seen .nil))

theorem success : Returns words .link true passes := Witness.schedule

#print axioms duplicate
#print axioms missing
#print axioms success
end LinkReference.Equivalence.DriverReachedRoute.Schedules
