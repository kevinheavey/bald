import DriverMissingRefusal
import DriverMissingNativeGates
import DriverRefusalDiskCases
import DriverRefusalReturns

/-! The renamed use on any disk with the two GNU operands. The job is
read at the returned binding, with no caller-supplied Stage.inputs,
candidate vector, Job.Returns, or failure equation. -/
namespace LinkReference.Equivalence.DriverMissingRefusal
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverProductionObserve DriverProductionRoot
open DriverReadJoin (Reader Contracts)
open DriverProductionRefusal (Job fromRoot)
open DriverRefusalJoined (layers project)
open DriverRefusalReturns (Work Tables Primitives choose)
open DriverRefusalWeak (ResultForPair Boundary)
open DriverRefusalRows (Access Handoff)
open DriverFreshExits (argv)
open DriverGnuDomain hiding argv
open DriverMissingNative (installed)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {σ α ρ ε G P R D L : Type} [Foreign σ] [Calls σ] [SharedTypes.Foreign α]
  [bald_input_parse.Foreign ρ] [bald_input_parse.Calls ρ]
  {reader : Reader ρ α} {i : BaldStage.Inner}
  (settings : LinkReference.Command.State → BaldStage.Settings)
  (tail : LinkRoutes.Calls (Bald.Types i α))
  (pick : BaldStage.Program α → Option (Job σ))

abbrev parser (i : BaldStage.Inner) (reader : Reader ρ α) :=
  Bald.front i (DriverReadJoin.source reader (DriverReadJoin.command settings))

abbrev guarded (reader : Reader ρ α) :=
  installed (parser settings i reader) tail (fromRoot (i := layers i α) pick)

def Evidence (reader : Reader ρ α) (x : DriverProductionRoot.Program (Bald.Types i α)) (j : Job σ) : Prop :=
  pick (project i x) = some j ∧ ResultForPair (project i x) j ∧
    Work j ∧ Primitives j ∧ j.args.require_defined.val = [] ∧
    ∃ access : Access σ, Handoff reader access (project i x) j ∧ Tables j access

/-- Both observations name the same job. In particular a translated
failure or an empty candidate vector cannot witness this branch. -/
def Reported (j : Job σ) : Prop :=
  (∃ h : Boundary j 0 2, ∃ cs f, choose j = ok cs ∧ cs.val = [(h.id,some (.File f),0#u8)]) ∧
  ∃ token back, j.call = ok (.Err token,j.res,back)

variable [bald_input_parse.Quiet ρ] [bald_input_parse.QuietTables ρ]
  [bald_input_parse.QuietClasses ρ]
  {d : CoreLink.Files} {r : Native (Bald.Types i α) ε G P R D L} {g : G} {pop : P}
  {p : DriverProductionObserve.Prepared (calls (parser settings i reader)
    (guarded settings tail pick reader)) (r.settings g) (r.objects pop)}

theorem disk (laws : Contracts reader) (reads : DriverScopeDisk.Reads d .renamed)
    (root : Option String) (other : String → String) (aux : DriverDriveSites.Aux ε G)
    (display : ε → String) (ready : aux.setup d argv = .ok ())
    (opened : r.expand d argv = .ok g)
    (direct : aux.implicitArgs g = .ok () ∧ aux.member g = .ok g)
    (loaded : r.load g = .ok pop)
    (raw : G → Inputs (BaldStage.Parsed α))
    (workers : (r.expand d argv).toOption.map (fun group => (r.settings group,raw group)) =
      ((groups (parser settings i reader) d (settings (DriverStripParity.state true paths))).mapM id).map
        (settings (DriverStripParity.state true paths),·))
    (objects : r.objects pop = (raw g).map Raw.object)
    (gates : Gates r pop p)
    (jobs : ∀ a, r.bind pop = .ok a → ∃ j, Evidence pick reader (selected r g pop a) j) :
    let c := guarded settings tail pick reader
    let native := DriverDriveSites.project r
      (DriverDriveRefusal.install aux d (DriverRefusalDisk.resolve root other) display) d
    (ClashesFor inv d argv ↔ System.beyond MissingPair.inputs MissingPair.program = none) ∧
    referenceFor inv d argv = none ∧
    (driven (i := layers i α) (calls (parser settings i reader) c)).link d argv = none ∧
    ∃ e, native.run d argv = .error e ∧
      (r.bind pop = .error e ∨ ∃ a j, r.bind pop = .ok a ∧
        pick (project i (selected r g pop a)) = some j ∧ Reported j ∧
        r.diagnose pop a = .error e) := by
  let f := parser settings i reader
  let c := guarded settings tail pick reader
  let x := settings (DriverStripParity.state true paths)
  have cmd : f.command d argv = some (x,paths) :=
    DriverReadJoin.interpreted settings (strip := true) (paths := paths) reads.domain
  have orig : f.command MissingPair.files argv = some (x,paths) :=
    DriverReadJoin.interpreted settings (strip := true) (paths := paths) MissingPair.member
  obtain ⟨here,there⟩ := prefixes reads cmd orig raw workers opened objects gates
  have scope : DriverScopeDisk.Scope d argv := ⟨rfl,_,reads⟩
  refine ⟨boundary reads,by rw [DriverScopeDisk.referenceCases scope,reads.kind],?_⟩
  cases bound : r.bind pop with
  | error e =>
    rw [bound] at here
    have start := DriverRefusalDisk.entry root other aux display r ready opened direct loaded scope
    refine ⟨?_,e,?_,.inl rfl⟩
    · rw [driven_link]
      exact LinkRoutes.link_none_inputs here
    · rw [start.result]
      change r.finish pop = _
      rw [gates.finish,bound]; rfl
  | ok a =>
    rw [bound] at here there
    obtain ⟨j,found,pair,work,primitives,empty,access,handoff,tables⟩ := jobs a bound
    have seen := DriverRefusalJoined.selected settings i c true laws
      (x := selected r g pop a) there
    obtain ⟨h⟩ := pair.missing
    obtain ⟨cs,file,_,chose,one,_⟩ := DriverRefusalReturns.selectOne h work
    obtain ⟨token,back,actual⟩ :=
      DriverRefusalReturns.reported seen handoff pair tables work primitives empty
    obtain ⟨bindSite,undefinedSite,_⟩ := DriverMissingNative.sites
      (front := f) (tail := tail) (pick := fromRoot (i := layers i α) pick)
      gates bound found actual
    obtain ⟨_,a',e,again,_,bad,run⟩ :=
      DriverRefusalDisk.missing root other aux display r ready opened direct loaded reads gates
        bindSite undefinedSite
    cases Except.ok.inj (again.symm.trans bound)
    refine ⟨?_,e,run,.inr ⟨a,j,rfl,found,⟨⟨h,cs,file,chose,one⟩,token,back,actual⟩,bad⟩⟩
    apply DriverProductionMissing.linkNone (i := layers i α) (x := selected r g pop a) here
    have live : r.kept a = c.kept p.dropped := gates.kept a bound
    change c.undefined _ _ _ (r.kept a) = none
    rw [live]
    exact undefinedSite

#print axioms disk
end LinkReference.Equivalence.DriverMissingRefusal
