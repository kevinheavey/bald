import DriverMissingPairDiagnostic
import DriverOpenPair
import DriverDirectLibPair
import DriverTwicePairModel

/-! A direct GNU batch with an unresolved strong PC32 reference.
Reuse the regular-offer walk and no-GC live set of the duplicate pair.
The diagnostic IDs here are assigned in first symbol occurrence order. -/
section
reach members from LinkReferenceSystemLimits in LinkReference.System
private abbrev archiveRows : SystemLink.Input → List SystemLink.ObjectFile := members
end

namespace LinkReference.Equivalence.DriverGnuDomain.MissingPair.Direct
open SystemLink DriverMissingStrong LinkRoutes DriverTwicePair
open DriverTwicePair.Model (types stages parse)
open DriverRouteEvidence.Witness (args o1 j1 src)
open SystemExample (b read_b)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 100000000

/-- The direct batch is already the entire input to selection. -/
theorem objects : (System.gathered j1 src o1 : CoreLink.Snapshot _).run files = .ok inputs := by
  have direct : ∀ p ∈ DriverOpenPair.entries.map Prod.fst, DriverGnuDomain.Direct files p :=
    DriverDomainOpen.directOfDomain (strip := true) member
  rw [DriverDomainOpen.gathered j1 src o1 (by kernel_rfl) (by kernel_rfl)
    DriverOpenPair.named direct]
  have left : DriverDomainOpen.edit files DriverOpenPair.reader "a.o" = .ok a := edit_a
  have right : DriverDomainOpen.edit files DriverOpenPair.reader "b.o" = .ok b :=
    DriverRouteEvidence.Witness.edit_b
  change ((["a.o","b.o"].mapM (DriverDomainOpen.edit files DriverOpenPair.reader)).map
    (List.map Input.object)) = .ok inputs
  simp only [List.mapM_cons,left,right]
  rfl

def symbols (us : List ObjectFile) : List InputSymbol :=
  (us.flatMap fun u => u.symbols.toList).filter (·.binding != 0)

def diagnosticTable (us : List ObjectFile) (bound : String → Walk) : Table :=
  let syms := symbols us
  let names := (syms.map (·.name)).eraseDups
  let globals := names.map fun name =>
    let refs := syms.filter fun s => s.name == name && s.location == .undefined
    let absent := (bound name).winner.isNone
    let strong := (refs.filter (·.binding != 2)).length
    let visibility := refs.foldl (fun v s => max v s.visibility) 0
    Row.mk name (if absent then 0 else 1) absent strong visibility
  { globals := globals.toArray
    undefined := globals.zipIdx.filterMap fun (g,i) => if g.rank == 0 then some i else none
    tail := globals.length
    lookup := fun f k => do
      let u ← us[f]?
      let s ← u.symbols[k]?
      if s.binding == 0 then none else names.findIdx? (· == s.name)
    fail := true
    reportObjects := true
    ignored := [] }

def references (us : List ObjectFile) (live : Nat → Nat → Bool) : List (Nat × Reloc) :=
  us.zipIdx.flatMap fun (u,f) => u.sections.toList.flatMap fun s =>
    if live f s.index then s.relocs.toList.map (f,·) else []

def calls : Calls types.types :=
  { stages false with
    undefined := fun _ us bound live =>
      if ((diagnosticTable us bound).errors (references us live)).isEmpty then some () else none }

def offers : Rows :=
  [[⟨"_start",1,.regular false⟩],[⟨"f",1,.regular false⟩]]

evaluated callerOffers : List (CoreLink.Offer Claim) := (a.summary {}).offers.toList

theorem offers_eq : rows [a,b] = offers := by
  simp only [rows,List.map_cons,List.map_nil,callerOffers_is,pair_offers.2]
  rfl

noncomputable def selected (u : ObjectFile) : LinkRoutes.Program types.types :=
  ⟨(),[u,b],walk false offers,fun _ _ => true⟩

theorem parsed :
    [("a.o",first),("b.o",LinkShared.second)].mapM parse = some [a,b] := by
  simp only [List.mapM_cons,parse,read_a,read_b]
  rfl

private theorem selection {fs u}
    (read : Ideal.objects calls fs args = some [u,b]) (bound : rows [u,b] = offers) :
    Stage.inputs calls fs args = some (selected u) := by
  have cmd : Ideal.command calls fs args = some ((),["a.o","b.o"]) := rfl
  have bind : Ideal.binding calls fs args = some (walk false offers) := by
    simp only [Ideal.binding,Ideal.winners,Ideal.dropped,Ideal.shards,cmd,read]
    change (if clean (rows [u,b]) (walk false (rows [u,b])) then
      some (walk false (rows [u,b])) else none) = some (walk false offers)
    rw [bound]; rfl
  have live : Ideal.live calls fs args = some (fun _ _ => true) := by
    simp only [Ideal.live,Ideal.dropped,cmd,read,bind]
    rfl
  exact LinkRoutes.program cmd read bind live

/-- Keep the input abstract while passing from selection to parsing, so the
kernel can use the mapM equality without decoding either object again. -/
private theorem objectsOfRaw {fs xs us} (raw : Ideal.raw calls fs args = some xs)
    (decoded : xs.mapM parse = some us) : Ideal.objects calls fs args = some us := by
  simp only [Ideal.objects,raw,Option.bind_eq_bind]
  exact decoded

theorem selects : Stage.inputs calls files args = some (selected a) :=
  selection (fs := files) (objectsOfRaw rfl parsed) offers_eq

/-- The parsed objects, in command order, are exactly the inputs tested
by the reference exclusion. There are no trailing inputs or groups. -/
theorem direct {p} (ok : Stage.inputs calls files args = some p) :
    inputs = p.files.map Input.object := by
  cases Option.some.inj (ok.symm.trans selects)
  rfl

/-- Reduce the opaque walk to its object case on just the two actual
reads. Lean does not generate this equation for a partial definition. -/
theorem noMembers_iff {p} (ok : Stage.inputs calls files args = some p) :
    NoMembers ↔ ∀ u ∈ p.files, archiveRows (.object u) = [] := by
  change inputs.flatMap archiveRows = [] ↔ _
  rw [direct ok]
  have flatten (xs : List ObjectFile) :
      (xs.map Input.object).flatMap archiveRows = [] ↔
        ∀ u ∈ xs, archiveRows (.object u) = [] := by
    rw [List.flatMap_map]
    simp
  exact flatten p.files

/-- Only these two applications of the object equation are needed. -/
def ObjectCase : Prop := ∀ u ∈ (selected a).files, archiveRows (.object u) = []

theorem noMembers : ObjectCase ↔ NoMembers := (noMembers_iff selects).symm

def rowsOf (p : LinkRoutes.Program types.types) := diagnosticTable p.files p.binding
def liveOf (p : LinkRoutes.Program types.types) := references p.files p.live

theorem observedRows :
    (rowsOf (selected a)).globals = #[⟨"_start",1,false,0,0⟩,⟨"g",0,true,1,0⟩,⟨"f",1,false,0,0⟩] ∧
    (rowsOf (selected a)).undefined = [1] ∧ (rowsOf (selected a)).tail = 3 ∧
    (rowsOf (selected a)).lookup 0 use.symbol = some 1 ∧
    liveOf (selected a) = [(0,use)] := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> kernel_rfl

theorem tracked : Tracks program report (rowsOf (selected a)) := by
  obtain ⟨globals,listed,tail,id,_⟩ := observedRows
  constructor
  · intro i g row lt rank
    rw [globals] at row
    rw [tail] at lt
    rw [listed]
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · have eq : g = ⟨"_start",1,false,0,0⟩ := Option.some.inj row.symm
      rw [eq] at rank; cases rank
    · exact List.mem_cons_self
    · have eq : g = ⟨"f",1,false,0,0⟩ := Option.some.inj row.symm
      rw [eq] at rank; cases rank
  · intro f r used k key
    unfold k
    rw [uses,List.mem_singleton,Prod.mk.injEq] at used
    obtain ⟨rfl,rfl⟩ := used
    obtain ⟨n,g,lookup,row,props⟩ := tracks.rows 0 use (by rw [uses]; simp) key
    have hn : n = 0 := Option.some.inj lookup.symm
    subst n
    have hg : g = ⟨"g",0,true,1,0⟩ := Option.some.inj row.symm
    subst g
    exact ⟨1,_,id,by rw [globals]; rfl,props⟩
  · exact fun _ => ⟨rfl,rfl,rfl⟩

/-- Replace the two input fields of the report by independent reader
observations, retaining the homes and kept sections checked by Fits. -/
noncomputable def observed := DriverDirectLibPair.report files src report

theorem observed_eq : observed = report := by
  obtain ⟨_,_,paths,libs,_⟩ := DriverDirectLibPair.selection
    (xs := DriverOpenPair.entries) (strip := true) (disk := files) member DriverOpenPair.named
    (j := j1) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    ((LinkEvaluate.go_is _ _).symm.trans opens) (by kernel_rfl) (by kernel_rfl)
    ((LinkEvaluate.go_is _ _).symm.trans programs) report []
  have names : observed.files = report.files := paths.trans (by rw [DriverOpenPair.named]; cbv)
  have empty : observed.libraries = report.libraries := libs
  change {report with files := observed.files, libraries := observed.libraries} = report
  rw [names,empty]

noncomputable def checks : Checks (i := types) calls where
  chosen _ := observed
  rows := rowsOf
  live := liveOf
  select x ok := by
    cases Option.some.inj (ok.symm.trans selects)
    rw [observed_eq]
    exact ⟨fits,tracked,by rw [uses,observedRows.2.2.2.2]; exact List.Subset.refl _⟩
  pass x ok := by
    change (if ((rowsOf x).errors (liveOf x)).isEmpty then some () else none) = some () at ok
    split at ok
    · exact List.isEmpty_iff.mp (by assumption)
    · cases ok

theorem rejects : (driven (i := types) calls).link files args = none := pipeline checks

theorem controls :
    (rowsOf (selected a)).errors (liveOf (selected a)) = [1] ∧
    (rowsOf (selected a)).errors (references [a,b] (fun f s => !(f == 0 && s == 1))) = [] ∧
    Stage.inputs calls DriverPositiveExample.PC.files args =
      some (selected DriverPositiveExample.PC.a) ∧
    (rowsOf (selected DriverPositiveExample.PC.a)).errors
      (liveOf (selected DriverPositiveExample.PC.a)) = [] := by
  refine ⟨?_,?_,?_,?_⟩
  · kernel_rfl
  · kernel_rfl
  · exact selection (fs := DriverPositiveExample.PC.files) Model.pc_parsed Model.callerRows
  · kernel_rfl

#print axioms objects
#print axioms noMembers_iff
#print axioms selects
#print axioms observed_eq
#print axioms tracked
#print axioms rejects
#print axioms controls
end LinkReference.Equivalence.DriverGnuDomain.MissingPair.Direct
