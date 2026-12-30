import DriverDirectKnowsIntake
import DriverDirectKnowsReport
import DriverDirectKnowsSymbols
import DriverGrowthChoice

/-! Positive selection for direct GNU inputs. The run is the regular
prefix model. The job, edited objects, resolution and atoms are the
reference's. The binding hypotheses below concern symbol rows only. -/
namespace LinkReference.Equivalence.DriverDirectKnows
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverRegularKeep DriverGnuDomain
open DriverDirectChoose (options plain)
open CoreLink (Files)
open DriverNoGrowth (position mem_sections)

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

reach regularName from DriverDirectChooseRows in LinkReference.Equivalence.DriverDirectChoose

variable {disk : Files} {paths : List String} {strip : Bool} {x : Run} {p : Selection}

theorem direct (domain : Domain disk (argv strip paths))
    (ask : AsksSystemFor inv disk (argv strip paths) p)
    (run : (driven (calls options strip)).select disk (argv strip paths) = some x) :
    p.link.source.files.size = paths.length ∧
    p.link.source.files.toList.map ObjectFile.path = paths ∧ Exact x p := by
  obtain ⟨ns,ok⟩ := choice domain ask run
  obtain ⟨names,all⟩ := reads domain (LinkRoutes.known run).2.1
  change (inputs x).map ObjectFile.path = paths at names
  have files : p.link.source.files = (inputs x).toArray := ordered ok fun u mem =>
    noCommon (all u mem).2.2.1 (all u mem).2.2.2
  have count : p.link.source.files.size = paths.length := by
    rw [files,List.size_toArray,← names,List.length_map]
  exact ⟨count,by rw [files,List.toList_toArray,names],
    selection domain run ok count plain.machine plain.gnu plain.script plain.defs (by kernel_rfl)⟩

/-- The report lists even repeated operands in command order. -/
theorem reportOrder (domain : Domain disk (argv strip paths))
    (run : (driven (calls options strip)).select disk (argv strip paths) = some x) :
    (seen x).files = Chosen.numbered paths := by
  have names : (inputs x).map ObjectFile.path = paths :=
    (reads domain (LinkRoutes.known run).2.1).1
  change Chosen.numbered ((inputs x).toArray.map ObjectFile.path).toList = _
  rw [Array.toList_map,List.toList_toArray,names]

/-- The same mask serves the report and the next stage. In particular
the report uses exactly the original relocation rows in atom order. -/
theorem retention (h : Exact x p) :
    DriverGrowthChoice.Same p [] (mask x) (seen x) ∧
    (seen x).uses (p.grown []) = p.atoms.toList.flatMap fun a =>
      (Chosen.original p a).relocs.toList.map (a.file,·) := by
  obtain ⟨_,within,empty,id⟩ := h.retention (base x)
  have same : DriverGrowthChoice.Same p [] (mask x) (seen x) :=
    ⟨empty.symm,empty,id,within,h.agrees (base x),h.selected,h.plain⟩
  refine ⟨same,?_⟩
  rw [same.uses]
  refine congrArg List.flatten (List.map_congr_left fun a mem => ?_)
  have yes := (h.sections (position a)).mpr
    (mem_sections.mpr ⟨a,Array.mem_toList_iff.mp mem,rfl⟩)
  rw [ite_eq_left yes]

/-- Compute the required keys from the reference without looking at
any model binding, reported home or kept bit. -/
def required (p : Selection) : List Key :=
  let uses := p.atoms.toList.flatMap fun a =>
    (Chosen.original p a).relocs.toList.map (a.file,·)
  (Chosen.roots p ++ uses.map fun u => p.link.key u.1 u.2.symbol).filter p.link.isGlobal

theorem used (h : Exact x p) : (seen x).used p = required p := by
  obtain ⟨same,uses⟩ := retention h
  rw [same.identity] at uses
  have offered : (seen x).offered p = [] := by simp [Chosen.offered,show (seen x).exports = {} from rfl]
  rw [Chosen.used,offered,uses,List.append_nil]
  rfl

/-- Compare the six rows. Only the definitions row needs binding facts. -/
theorem fits (domain : Domain disk (argv strip paths))
    (ask : AsksSystemFor inv disk (argv strip paths) p)
    (run : (driven (calls options strip)).select disk (argv strip paths) = some x)
    (rows : ∀ k ∈ required p, Regular p k) :
    (seen x).Fits (p.grown []) := by
  obtain ⟨_,_,h⟩ := direct domain ask run
  obtain ⟨_,ok⟩ := choice domain ask run
  obtain ⟨names,all⟩ := reads domain (LinkRoutes.known run).2.1
  obtain ⟨opts,libs,_⟩ := DriverDirectChoose.slots plain ok
  have static : p.options.static = true := by simp [Options.static,opts,plain.exec]
  have files : (seen x).sameFiles (p.grown []) = true := by
    apply (DriverDirectChoose.files plain ok _ []).mpr
    have keep : paths.filter Chosen.regularPath = paths :=
      List.filter_eq_self.mpr fun s mem => regularName (DriverDomainOpen.directOfDomain domain s mem).1
    rw [reportOrder domain run,names,keep]
  have loaded := (DriverNoLibChoice.exactLoads (p := p) libs (seen x)).mpr rfl
  have vis : (seen x).shown p = [] := by simp [Chosen.shown,exportable,exportedFor,static]
  have exports : (seen x).misexported p = [] := by
    simp [Chosen.misexported,exported,exportable,exportedFor,static,show (seen x).exports = {} from rfl]
  have defs := definitions run h.files (fun u mem => (all u mem).1) (by
    intro k mem
    apply evidence ok (fun u hu => noCommon (all u hu).2.2.1 (all u hu).2.2.2)
      (List.mem_filter.mp mem).2
    exact rows k (by rwa [← used h]))
  have lost : (seen x).lost p = [] := (h.retention (base x)).1
  rw [(retention h).1.identity] at files ⊢
  simp [Chosen.Fits,Chosen.conditions,files,loaded,vis,exports,defs,lost]

/-- Supply later interpretations separately. This prefix makes no
claim about the scan, addresses or output of a Rust execution. -/
def meaning (later : Meanings Run types.Slots (types.Sections × types.Addresses)) :=
  {later with invocation := inv, on := Domain
              knows := fun (x : Run) (p : Selection) kept => p.link.source.files = (inputs x).toArray ∧
                (seen x).Fits p ∧ (seen x).Within p ∧ kept = mask x}

variable {later : Meanings Run types.Slots (types.Sections × types.Addresses)}

/-- The positive knowledge field already follows before requiring a
successful reference image. -/
theorem knows (later : Meanings Run types.Slots (types.Sections × types.Addresses))
    (domain : Domain disk (argv strip paths))
    (ask : AsksSystemFor inv disk (argv strip paths) p)
    (run : (driven (calls options strip)).select disk (argv strip paths) = some x)
    (rows : ∀ k ∈ required p, Regular p k) :
    (meaning later).knows x (p.grown []) (mask x) := by
  have h := (direct domain ask run).2.2
  have same := (retention h).1
  refine ⟨h.files,fits domain ask run rows,?_,rfl⟩
  rw [same.identity]
  exact same.within

theorem chose (linked : Linked (meaning later) disk (argv strip paths) p)
    (run : (driven (calls options strip)).select disk (argv strip paths) = some x)
    (rows : ∀ k ∈ required p, Regular p k) :
    Chose (meaning later) disk (argv strip paths) p [] (mask x) x :=
  ⟨linked,rfl,knows later linked.1 linked.2.1 run rows⟩

/-- Recover agreement even if the downstream proof was handed abstract
witnesses of the positive select claim. -/
theorem witnesses {extra : List Section} {kept : Section → Bool}
    (run : (driven (calls options strip)).select disk (argv strip paths) = some x)
    (ok : Chose (meaning later) disk (argv strip paths) p extra kept x) :
    extra = [] ∧ (∀ s, kept s = true ↔ s ∈ p.sections) ∧
      DriverGrowthChoice.Same p extra kept (seen x) := by
  have h := (direct ok.linked.1 ok.linked.2.1 run).2.2
  obtain rfl := Selection.allows_nil ok.allowed h.selected.off
  obtain ⟨_,_,_,rfl⟩ := ok.knows
  exact ⟨rfl,h.sections,(retention h).1⟩

#print axioms direct
#print axioms reportOrder
#print axioms retention
#print axioms used
#print axioms fits
#print axioms knows
#print axioms chose
#print axioms witnesses
end LinkReference.Equivalence.DriverDirectKnows
