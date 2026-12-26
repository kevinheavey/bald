import DriverOpenPairControls
import DriverNoGrowPairRoute

/-! Direct GNU objects through the route fixture. Its parser only checks ELF
magic. For the PC32 pair we also decode the returned bytes with ObjectFile.read
and compare the resulting file slots to resolution. -/
namespace LinkReference.Equivalence.DriverOpenSelect
open CoreLink DriverDomainOpen DriverPositiveExample
open DriverGnuDomain (regular Direct Domain)
open DriverOpenPair (Batch Raw entries reader)
open DriverRouteEvidence.Witness (stages types args src j1 o1)
open DriverNoGrowPair (Run pair marks)
open SystemLink (ObjectFile Input)
open SystemLink.Stages.Chosen (numbered)
open SystemLink.Stages (Chosen)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {d : Files}

private theorem parseRegular {b : ByteArray} (h : regular b = true) :
    stages.parse b = some b := by
  simp only [regular,DriverGnuDomain.header,Bool.and_eq_true,and_assoc] at h
  obtain ⟨_,_,_,elf,_⟩ := h
  change (if SystemLink.isElf b then some b else none) = _
  rw [elf,ite_eq_left rfl]

private theorem collect (os : List ObjectFile)
    (reads : ∀ f ∈ os, d.read f.path = some f.bytes ∧ regular f.bytes = true) :
    stages.select d () (os.map ObjectFile.path) = some (os.map ObjectFile.bytes) ∧
    (os.map ObjectFile.bytes).mapM stages.parse = some (os.map ObjectFile.bytes) := by
  change (os.map ObjectFile.path).mapM d.read = _ ∧ _
  induction os with
  | nil => exact ⟨rfl,rfl⟩
  | cons f fs ih =>
    obtain ⟨read,small⟩ := reads f List.mem_cons_self
    obtain ⟨tail,parsed⟩ := ih (fun g hg => reads g (List.mem_cons_of_mem _ hg))
    constructor
    · rw [List.map_cons,List.map_cons,List.mapM_cons,read,tail]
      rfl
    · erw [List.map_cons,List.mapM_cons,parseRegular small,parsed]
      rfl

/-- No distinctness assumption on the paths. The index i is the file slot,
while the second component of the name counts earlier equal paths. -/
theorem direct {xs : List Entry} {r : System.Reader} {os : List ObjectFile}
    (full : Full r) (paths : ∀ p ∈ xs.map Prod.fst, Direct d p)
    (opened : (System.openInputs r (arguments xs) : Snapshot _).run d =
      .ok (os.map Input.object)) :
    os.map ObjectFile.path = xs.map Prod.fst ∧
    stages.select d () (xs.map Prod.fst) = some (os.map ObjectFile.bytes) ∧
    (os.map ObjectFile.bytes).mapM stages.parse = some (os.map ObjectFile.bytes) ∧
    ∀ i : Nat, ∀ hi : i < xs.length,
      (numbered (os.map ObjectFile.path))[i]? =
        some (xs[i].1, ((xs.take i).map Prod.fst).count xs[i].1) := by
  obtain ⟨fs,eq,names,_,atIndex⟩ := positions full paths opened
  have same : os = fs := (List.map_inj_right (f := Input.object) fun _ _ => Input.object.inj).mp eq
  subst fs
  have len := congrArg List.length names
  simp only [List.length_map] at len
  have reads : ∀ f ∈ os, d.read f.path = some f.bytes ∧ regular f.bytes = true := by
    intro f mem
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    obtain ⟨g,slot,path,read,small,_⟩ := atIndex i (by omega)
    rw [List.getElem?_map,List.getElem?_eq_getElem hi] at slot
    have id : os[i] = g := Input.object.inj (Option.some.inj slot)
    rw [id,path]
    exact ⟨read,small⟩
  obtain ⟨selected,parsed⟩ := collect os reads
  rw [names] at selected
  refine ⟨names,selected,parsed,fun i hi => ?_⟩
  obtain ⟨_,_,_,_,_,count⟩ := atIndex i hi
  exact count

/-- The remaining fixture calls bind to unit and keep every section. -/
private theorem route {paths : List String} {bs : List ByteArray}
    (opened : stages.openInputs d args = some ((),paths))
    (selected : stages.select d () paths = some bs)
    (parsed : bs.mapM stages.parse = some bs) :
    (driven stages).select d args = some ⟨(),bs,(),fun _ _ => true⟩ := by
  change LinkRoutes.Stage.inputs stages d args = _
  unfold LinkRoutes.Stage.inputs
  rw [opened]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [selected]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [parsed]
  rfl

/-- Decode by position, using the same list of names as the route. -/
def decode (paths : List String) (bs : List ByteArray) :=
  (paths.zip bs).mapM fun item => ObjectFile.read item.1 item.2

structure Corresponds (d : Files) (x : Run) (os : List ObjectFile) : Prop where
  opened : (System.openInputs reader src.files : Snapshot _).run d = .ok (os.map Input.object)
  names : numbered (os.map ObjectFile.path) = [("a.o",0),("b.o",0)]
  start : stages.openInputs d args = some ((),os.map ObjectFile.path)
  selected : stages.select d () (os.map ObjectFile.path) = some x.files
  parsed : x.files.mapM stages.parse = some x.files
  bytes : x.files = os.map ObjectFile.bytes
  decoded : decode (os.map ObjectFile.path) x.files = .ok os
  resolved : PC.program.link.source.files = os.toArray

/-- Looking up the same ordinal on both sides preserves the bytes, including
out-of-bounds lookups. The reference units come from these opened paths. -/
theorem Corresponds.ids {x : Run} {os : List ObjectFile} (c : Corresponds d x os) :
    Chosen.units PC.program = #[("a.o",0),("b.o",0)] ∧
    ∀ i : Nat, x.files[i]? = PC.program.link.source.files[i]?.map ObjectFile.bytes ∧
      (Chosen.units PC.program)[i]? = (numbered (os.map ObjectFile.path))[i]? := by
  have units : Chosen.units PC.program = (numbered (os.map ObjectFile.path)).toArray := by
    rw [Chosen.units,c.resolved,Array.toList_map,List.toList_toArray]
  refine ⟨by rw [units,c.names],fun i => ?_⟩
  erw [units,c.bytes,c.resolved,List.getElem?_map,List.getElem?_toArray,List.getElem?_toArray]
  exact ⟨rfl,rfl⟩

theorem batch (h : Batch d) :
    (driven stages).select d args = some pair ∧
    ∃ os, Corresponds d pair os := by
  obtain ⟨a,b,opened,names,first,second,_⟩ := h.ordered
  have eq := Except.ok.inj (opened.symm.trans h.opened)
  have ha : a = PC.a := Input.object.inj (List.cons.inj eq).1
  have hb : b = SystemExample.b := Input.object.inj (List.cons.inj (List.cons.inj eq).2).1
  let os := [a,b]
  have paths : ∀ p ∈ entries.map Prod.fst, Direct d p :=
    directOfDomain (strip := true) h.domain
  have input := opened
  rw [h.named] at input
  obtain ⟨ps,selected,parsed,_⟩ := direct (os := os) h.full paths input
  have bytes : os.map ObjectFile.bytes = pair.files := by
    simp only [os,List.map_cons,List.map_nil,first,second]
    rfl
  rw [← ps,bytes] at selected
  rw [bytes] at parsed
  have start : stages.openInputs d args = some ((),os.map ObjectFile.path) := by
    rw [ps]
    change (if args = args then some ((),["a.o","b.o"]) else none) = _
    rw [ite_eq_left rfl]
    rfl
  refine ⟨route start selected parsed,os,opened,names,start,selected,parsed,bytes.symm,?_,?_⟩
  · rw [ps]
    change (List.mapM (fun item : String × ByteArray => ObjectFile.read item.1 item.2)
      [("a.o",PC.first),("b.o",LinkShared.second)]) = _
    simp only [List.mapM_cons,PC.read_a,SystemExample.read_b,os,ha,hb]
    rfl
  · rw [DriverNoGrowPair.objects]
    simp only [os,ha,hb]

/-- The route's two successful ELF checks alone do not identify the pair.
Recover both reads from the returned slots, even on a different snapshot. -/
theorem exactPair (domain : Domain d args) :
    (driven stages).select d args = some pair ↔
    (System.openInputs reader src.files : Snapshot _).run d = .ok PC.inputs := by
  refine ⟨fun ok => ?_,fun opened => (batch ((DriverOpenPair.exactReads domain).mp opened).batch).1⟩
  have paths : ∀ p ∈ ["a.o","b.o"], Direct d p :=
    directOfDomain (strip := true) domain
  obtain ⟨_,_,ka,a,ra,sa⟩ := paths "a.o" (by simp)
  obtain ⟨_,_,kb,b,rb,sb⟩ := paths "b.o" (by simp)
  have start : stages.openInputs d args = some ((),["a.o","b.o"]) := by
    change (if args = args then some ((),["a.o","b.o"]) else none) = _
    exact ite_eq_left rfl
  have selected : stages.select d () ["a.o","b.o"] = some [a,b] := by
    change ["a.o","b.o"].mapM d.read = _
    simp only [List.mapM_cons,ra,rb]
    rfl
  have parsed : [a,b].mapM stages.parse = some [a,b] := by
    erw [List.mapM_cons,parseRegular sa,List.mapM_cons,parseRegular sb]
    rfl
  have eq : [a,b] = [PC.first,LinkShared.second] :=
    congrArg (fun x : Run => x.files) (Option.some.inj ((route start selected parsed).symm.trans ok))
  obtain ⟨rfl,tail⟩ := List.cons.inj eq
  obtain ⟨rfl,_⟩ := List.cons.inj tail
  exact (DriverOpenPair.exactReads domain).mpr ⟨ka,kb,ra,rb⟩

open LinkEvaluate in
private theorem programOf (h : Batch d) :
    (System.program j1 : Snapshot _).run d = .ok PC.program := by
  have source := (go_is _ _).trans h.source
  have target := (go_is _ _).trans h.target
  have settings := (go_is _ _).trans h.settings
  have gathered := (go_is _ _).trans h.gathered
  have behind : go (System.behind j1 src o1 PC.inputs) d = .ok [] := by
    rw [go_is]
    exact congrFun (show (System.behind j1 src o1 PC.inputs : Snapshot _).run =
      fun _ => .ok [] from by kernel_rfl) d
  have opened : go (System.opened j1) d = .ok (src,o1,PC.inputs) := by
    apply Eq.trans _ PC.opens
    unfold System.opened
    simp only [go_bind,source,PC.sources,ok_bind,target,PC.target,settings,PC.setting,
      gathered,PC.gathers,show PC.inputs.isEmpty = false from rfl,Bool.false_eq_true,
      ite_false,behind,PC.behinds,go_lift,go_pure]
  rw [← go_is]
  apply Eq.trans _ PC.programs
  unfold System.program
  simp only [go_bind,opened,PC.opens,ok_bind,go_lift]

/-- Keep the no-growth obligations and require decoding at the resolved
indices. The scope depends only on the raw command and two disk lookups. -/
noncomputable def model : Meanings Run types.Slots (types.Sections × types.Addresses) :=
  { DriverNoGrowPair.model with
    on := fun disk argv => Raw disk ∧ argv = args
    knows := fun x p kept => DriverNoGrowPair.model.knows x p kept ∧
      let os := p.link.source.files.toList
      x.files = os.map ObjectFile.bytes ∧
      decode (os.map ObjectFile.path) x.files = .ok os ∧
      Chosen.units p = #[("a.o",0),("b.o",0)] }

theorem claim : SelectClaim (driven stages) model := by
  constructor
  · intro disk argv p x linked ok
    obtain ⟨raw,rfl⟩ := linked.1
    have h := raw.batch
    obtain ⟨run,os,c⟩ := batch h
    have same : p = PC.program := by
      obtain ⟨⟨_,_,parsed,_,_,_,_⟩,_,program,_,_⟩ := linked.2.1
      cases Except.ok.inj (parsed.symm.trans h.parsed)
      rw [h.job] at program
      exact Except.ok.inj (program.symm.trans (programOf h))
    subst p
    have eq := Option.some.inj (ok.symm.trans run)
    subst x
    refine ⟨[],marks pair #[PC.a,SystemExample.b],linked,DriverNoGrowPair.chose.allowed,
      DriverNoGrowPair.chose.knows,?_⟩
    have unchanged := DriverNoGrowPair.selection.unchanged {} DriverNoGrowPair.plain
    rw [DriverNoGrowPair.selection.extra] at unchanged
    rw [unchanged]
    refine ⟨?_,?_,c.ids.1⟩
    · rw [c.resolved,List.toList_toArray]
      exact c.bytes
    · rw [c.resolved,List.toList_toArray]
      exact c.decoded
  · rintro disk argv p ⟨⟨raw,rfl⟩,_,_⟩
    left
    rw [(batch raw.batch).1]
    rfl

theorem controls :
    Linked model PC.files args PC.program ∧ ¬ Excused PC.program ∧
    (driven stages).select PC.files args = some pair ∧
    (driven stages).select DriverOpenPair.replaced args ≠ some pair := by
  refine ⟨⟨⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩,DriverNoGrowPair.linked.2⟩,PC.unexcused,
    (batch DriverOpenPair.positive).1,fun ok => ?_⟩
  exact DriverOpenPair.changed.2 ((exactPair DriverOpenPair.changed.1).mp ok)

#print axioms direct
#print axioms Corresponds.ids
#print axioms batch
#print axioms exactPair
#print axioms claim
#print axioms controls
end LinkReference.Equivalence.DriverOpenSelect
