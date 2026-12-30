import DriverStripClaimsMeaning
import DriverMapFinish
import DriverPairFinishStrip

/-! Direct meaning of the finished GNU PC32 pair. The reference runs the
parsed strip stage. The Calls fixture parses build IDs and supplies a fixed
image and placement. Neither computation executes the Rust driver. -/
namespace LinkReference.Equivalence.DriverStripClaims
open CoreLink DriverGnuDomain DriverPositiveExample DriverStripPair
open DriverOpenPair (Raw)
open DriverStripParity.Controls (paths)
open DriverDiskStable (request stable)
open DriverFinishTrace.Example (actual base load options bytes)
open DriverStaticOpenFinish (disabled)
open DriverStaticOpenFinish.Example (run written)
open DriverWitness (programOf)
open SystemLink.Meaning (Means failures)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

variable {d : Files}

/-- Use the selection and bytes obtained by the caller, even for the two
mixed option histories. No existential pre-finish file is needed. -/
theorem returned (h : Raw d) (r : DriverStripPair.Request) {p b}
    (asked : AsksSystemFor inv d (raw r) p) (linked : referenceFor inv d (raw r) = some b) :
    failures p PC.places b = .ok [] ∧ Means p b ∧ Shows p b := by
  have sel := DriverAuditExcused.uniqueSelection asked (DriverDiskStable.asks r h)
  have out := Option.some.inj (linked.symm.trans (DriverDiskStable.linksOn r h))
  subst p b
  have ok := checked r
  have right := SystemLink.Meaning.means_of_failures ok
  exact ⟨ok,right,_,.inl rfl,SystemLink.Meaning.tells_of_failures ok rfl⟩

/-- On the two ordinary commands, disable identify only after checking
the width of the selected setting. The fixture's other build-ID choices
are untouched. -/
theorem model (h : Raw d) (strip : Bool) :
    LinkRoutes.Stage.link actual d (argv strip paths) =
      LinkRoutes.Stage.link (disabled actual) d (argv strip paths) ∧
    LinkRoutes.Stage.link actual d (argv strip paths) = some PC.file := by
  have s := stable h strip
  obtain ⟨_,parse,_,_,off⟩ := DriverBuildIdPair.interpreted s.domain
  have loaded : load d (argv strip paths) = some run := by
    unfold load
    rw [parse]
    simp only [Except.toOption,Option.bind_eq_bind,Option.bind_some,off]
  have chosen : (driven actual).select d (argv strip paths) = some (programOf run) := by
    unfold driven LinkRoutes.Stage.inputs
    dsimp only [actual,DriverIdentifyCall.install,base]
    rw [loaded]
    rfl
  obtain ⟨identity,equal⟩ := DriverMapFinish.compare options bytes (fun _ => rfl)
    s.domain s.selected rfl chosen
  have made : (driven actual).write (programOf run) run ((),()) = some PC.file :=
    written run ((),())
  exact ⟨equal,(DriverFinishTrace.lastCall chosen rfl rfl made).trans (identity _)⟩

/-- Both computations have direct meaning at the same places. Running
the parsed reference finish on the model return gives the reference
return exactly, including the symbol directory in the plain case. -/
theorem pair (h : Raw d) (strip : Bool) :
    ∃ j : Command.Job, ∃ p b y,
      (do
        let s ← inv.interpret (argv strip paths)
        s.job.retained : Snapshot _).run d = .ok j ∧
      j.finish.strip = (if strip then .all else .nothing) ∧
      AsksSystemFor inv d (argv strip paths) p ∧ ¬ Excused p ∧
      LinkRoutes.Stage.link actual d (argv strip paths) = some b ∧
      (SystemLink.Finish.stage j.finish PC.image).run Command.fixedBytes b = .ok y ∧
      referenceFor inv d (argv strip paths) = some y.file ∧
      (y.file = b ↔ strip = true) ∧
      (∀ i, DriverPairFinish.Example.Region i → y.file.data[i]? = b.data[i]?) ∧
      failures p PC.places b = .ok [] ∧ failures p PC.places y.file = .ok [] ∧
      Means p b ∧ Means p y.file := by
  have s := stable h strip
  have replay := (model h strip).2.trans (congrArg some PC.file_is)
  obtain ⟨b,y,w,_,_,ran,eq,region⟩ := DriverPairFinish.Example.modes (mode (request strip))
  have same := Except.ok.inj (w.symm.trans PC.writes)
  subst b
  obtain ⟨z,runZ,out⟩ := finished (mode (request strip))
  have sameRun := Except.ok.inj (runZ.symm.trans ran)
  subst z
  have file : y.file = output (request strip) := out
  have link := s.linked.trans (congrArg some file.symm)
  have ref := link
  have ask := s.selected
  have args : argv strip paths = raw (request strip) := by cases strip <;> rfl
  rw [args] at ask ref
  obtain ⟨ok,right,_⟩ := returned h _ ask ref
  have before : failures PC.program PC.places PC.own = .ok [] := checked .stripped
  refine ⟨command (request strip),_,_,_,?_,?_,s.selected,(s.unique _ s.selected).2,
    replay,ran,link,eq.trans ?_,region,
    before,ok,SystemLink.Meaning.means_of_failures before,right⟩
  · rw [args,DriverStripPair.interpret]
    exact (LinkEvaluate.go_is _ _).symm.trans (DriverDiskStable.kept (request strip) d)
  · cases strip <;> rfl
  · cases strip <;> simp [request,mode]

/-- A disk with a third object exercises both successful branches.
Only the plain result differs from the fixture's return. -/
theorem nonvacuous :
    ∃ d : Files, Raw d ∧ d.read "third.o" = some PC.first ∧ PC.files.read "third.o" = none ∧
      ∀ strip, ∃ p b out, AsksSystemFor inv d (argv strip paths) p ∧
        LinkRoutes.Stage.link actual d (argv strip paths) = some b ∧
        referenceFor inv d (argv strip paths) = some out ∧
        (out = b ↔ strip = true) ∧ Means p b ∧ Means p out := by
  let disk : Files :=
    {PC.files with read := fun path => if path = "third.o" then some PC.first else PC.files.read path}
  have h : Raw disk := ⟨rfl,rfl,rfl,rfl⟩
  refine ⟨disk,h,rfl,rfl,?_⟩
  intro strip
  obtain ⟨_,p,b,y,_,_,ask,_,replay,_,link,eq,_,_,_,left,right⟩ := pair h strip
  exact ⟨p,b,y.file,ask,replay,link,eq,left,right⟩

#print axioms returned
#print axioms model
#print axioms pair
#print axioms nonvacuous
end LinkReference.Equivalence.DriverStripClaims
