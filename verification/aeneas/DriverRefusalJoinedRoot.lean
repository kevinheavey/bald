import DriverRefusalJoinedSite
import DriverRefusalWeak

/-! Connect the reader and the local undefined row to the serial diagnostic
in the very program reached by Stage.inputs. Synthetic image symbols make
the all-globals provider condition false on this input. -/
namespace LinkReference.Equivalence.DriverRefusalJoined
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverDiagLive DriverDiagnosticRoom DriverProductionRefusal
open DriverReadJoin (Reader Contracts)
open DriverProductionRoot.Bald (Types)
open DriverGnuDomain.MissingPair (files)
open DriverRefusalRows (Access Handoff rows)
open DriverRefusalWeak (Boundary ResultForPair)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {α ρ δ : Type} [SharedTypes.Foreign α] [bald_input_parse.Foreign ρ]
  [bald_input_parse.Calls ρ] [Foreign δ] [Calls δ]
  {r : Reader ρ α} {a : Access δ} {j : Job δ}
  {p : BaldStage.Program α}

/-- The input occurrence, relocation and selected global all use the
same id. In particular the local row survives the stage projection. -/
def Local (p : BaldStage.Program α) (a : Access δ) (j : Job δ) : Prop :=
  ∃ h : Boundary j 0 2, (∃ site : PC32 h.ref (rows a.toIteratorLaws), SameSite p a h.ref site) ∧
    ∃ g, p.binding.globals[(show Std.U32 from h.id).val]? = some g ∧
      g.def = .WeakUndef ∧ g.def ≠ .DeferredUndef ∧ g.rank.val = 0 ∧ 3 ≤ g.strong.val

theorem localRow (seen : Seen r p.files) (handoff : Handoff r a p j)
    (pair : ResultForPair p j) : Local p a j := by
  obtain ⟨h⟩ := pair.missing
  obtain ⟨g,is,rank,weak,_,strong⟩ := h.chosen
  obtain ⟨b,atB,br,bs,_,bw⟩ := handoff.same.globals _ _ is
  exact ⟨h,locate seen handoff h.ref h.file h.index,b,atB,bw.mpr weak,
    by rw [bw.mpr weak];simp,by rw [br,rank];rfl,by rw [bs];exact strong⟩

abbrev layers (i : BaldStage.Inner) (α : Type) [SharedTypes.Foreign α] :=
  DriverProductionRoot.between (Types i α)

abbrev project (i : BaldStage.Inner) (x : DriverProductionRoot.Program (Types i α)) :=
  DriverProductionRoot.Bald.asBald (i := i) x

variable (settings : LinkReference.Command.State → BaldStage.Settings) (i : BaldStage.Inner)
  (tail : LinkRoutes.Calls (Types i α)) (strip : Bool)
  {x : DriverProductionRoot.Program (Types i α)}
  {pick : BaldStage.Program α → Option (Job δ)}

theorem selected [bald_input_parse.Quiet ρ] [bald_input_parse.QuietTables ρ]
    [bald_input_parse.QuietClasses ρ] (laws : Contracts r)
    (sel : LinkRoutes.Stage.inputs (front settings i r tail) files (args strip) = some x) :
    Seen r (project i x).files := by
  obtain ⟨us,objects,seen⟩ := read settings i laws tail strip
  have eq : (project i x).files = us := Option.some.inj ((LinkRoutes.known sel).2.1.symm.trans objects)
  rw [eq]
  exact seen

theorem close (sel : LinkRoutes.Stage.inputs (front settings i r tail) files (args strip) = some x)
    (found : pick (project i x) = some j) (seen : Seen r (project i x).files)
    (handoff : Handoff r a (project i x) j) (pair : ResultForPair (project i x) j)
    (host : Std.Usize.max = 2^64 - 1) (returns : j.Returns) :
    let c := front settings i r tail
    let adapter := fromRoot (i := layers i α) pick
    let calls := connect (i := stages (layers i α) α) c adapter
    Local (project i x) a j ∧ ¬ Nonempty (Hit j) ∧
      (∃ e, run (i := stages (layers i α) α) c adapter x = .error (some e)) ∧
      calls.undefined x.settings x.files x.binding x.live = none ∧
      (driven (i := stages (layers i α) α) calls).link files (args strip) = none := by
  have evidence := localRow seen handoff pair
  refine ⟨evidence,pair.noHit,?_⟩
  obtain ⟨h,⟨site,_⟩,_⟩ := evidence
  exact Boundary.root (a := layers i α) (α := α) (c := front settings i r tail)
    (x := x) (pick := pick) sel found h site host
    (fun o _ => DriverRefusalRows.decoded a.toIteratorLaws o)
    (DriverRefusalRows.beyond a.toIteratorLaws _) (capacity seen handoff) returns

#print axioms localRow
#print axioms selected
#print axioms close
end LinkReference.Equivalence.DriverRefusalJoined
