import DriverDomainOpen
import DriverGnuDomainExamples
import DriverPositiveExampleCommand

/-! The raw ld.bfd command through the direct object batch. The two
lookups suffice even when the snapshot knows other files or uses other
canonical names. Conversely the ordered result determines both reads
on the raw GNU domain. -/
namespace LinkReference.Equivalence.DriverOpenPair
open CoreLink DriverGnuDomain DriverDomainOpen
open DriverPositiveExample
open DriverRouteEvidence.Witness (args stateOf job_ j1 src o1)
open LinkShared (second)
open SystemExample (b)
open SystemLink.Stages.Chosen (numbered)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

structure Raw (d : Files) : Prop where
  knownA : d.known "a.o" = true
  knownB : d.known "b.o" = true
  readA : d.read "a.o" = some PC.first
  readB : d.read "b.o" = some second

def entries : List Entry := [("a.o",{static := true}),("b.o",{static := true})]
noncomputable def reader : System.Reader := ⟨j1.finish,o1⟩

theorem full : Full reader := by constructor <;> kernel_rfl

theorem named : src.files = arguments entries := by kernel_rfl

variable {d : Files}

theorem Raw.domain (h : Raw d) : Domain d args := by
  refine ⟨true,["a.o","b.o"],rfl,by decide,by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide +kernel,by decide +kernel,h.knownA,_,h.readA,caller⟩
  · exact ⟨by decide +kernel,by decide +kernel,h.knownB,_,h.readB,callee⟩

private def recorded (name : String → String) : Files :=
  {PC.files with known := fun p => p == "a.o" || p == "b.o", canonical := name}

private theorem extendsRecorded (h : Raw d) : (recorded d.canonical).Within d := by
  intro p hp
  change (p == "a.o" || p == "b.o") = true at hp
  simp only [Bool.or_eq_true,beq_iff_eq] at hp
  rcases hp with rfl | rfl
  · exact ⟨h.knownA,h.readA,rfl⟩
  · exact ⟨h.knownB,h.readB,rfl⟩

/-- Keep the actual intermediate values so downstream proofs can rewrite
the command, source list and reader without choosing new witnesses. -/
structure Batch (d : Files) : Prop where
  domain : Domain d args
  expanded : (inv.expand args : Snapshot _).run d = .ok args
  parsed : (inv.interpret args : Snapshot _).run d = .ok stateOf
  job : stateOf.job = j1
  source : (j1.read : Snapshot _).run d = .ok (src,none)
  target : (System.target src : Snapshot _).run d = .ok .x86
  settings : (System.settings (System.yielding j1) .x86 none : Snapshot _).run d = .ok o1
  named : src.files = arguments entries
  full : Full reader
  opened : (System.openInputs reader src.files : Snapshot _).run d = .ok PC.inputs
  gathered : (System.gathered j1 src o1 : Snapshot _).run d = .ok PC.inputs

theorem Raw.batch (h : Raw d) : Batch d := by
  have transfer {α} (x : Snapshot α) {v}
      (ok : (fun name => x.run (recorded name)) = fun _ => .ok v) :
      x.run d = .ok v := x.steady (extendsRecorded h) (congrFun ok d.canonical)
  have direct : ∀ p ∈ entries.map Prod.fst, Direct d p :=
    directOfDomain (strip := true) h.domain
  have edits : ((entries.map Prod.fst).mapM (edit d reader)).map
      (List.map SystemLink.Input.object) = .ok PC.inputs := by
    have a : edit d reader "a.o" = .ok PC.a := by rw [edit,h.readA]; exact PC.edit_a
    have b' : edit d reader "b.o" = .ok b := by rw [edit,h.readB]; exact PC.edit_b
    change (List.mapM (edit d reader) ["a.o","b.o"]).map _ = _
    simp only [List.mapM_cons,a,b']
    rfl
  refine ⟨h.domain,?_,?_,job_,?_,?_,?_,named,full,?_,?_⟩
  · rw [expansion h.domain]; rfl
  · have parsed := DriverStripParity.parsed (strip := true) (paths := ["a.o","b.o"]) h.domain
    rw [show args = argv true ["a.o","b.o"] from rfl,parsed]
    rfl
  · apply transfer; kernel_rfl
  · apply transfer; kernel_rfl
  · apply transfer; kernel_rfl
  · rw [named,openInputs reader direct]
    exact edits
  · rw [gathered j1 src o1 (by kernel_rfl) (by kernel_rfl) named direct]
    exact edits

/-- Invert the two positions of the returned batch. In particular, a
different regular file at the right path cannot stand in for its bytes. -/
theorem exactReads (domain : Domain d args) :
    (System.openInputs reader src.files : Snapshot _).run d = .ok PC.inputs ↔ Raw d := by
  refine ⟨fun ok => ?_,fun h => h.batch.opened⟩
  have direct : ∀ p ∈ entries.map Prod.fst, Direct d p :=
    directOfDomain (strip := true) domain
  rw [named] at ok
  obtain ⟨_,_,_,_,atIndex⟩ := positions full direct ok
  obtain ⟨x,hx,_,rx,_⟩ := atIndex 0 (by decide)
  obtain ⟨y,hy,_,ry,_⟩ := atIndex 1 (by decide)
  have ax : PC.a = x := SystemLink.Input.object.inj (Option.some.inj hx)
  have by' : b = y := SystemLink.Input.object.inj (Option.some.inj hy)
  subst x y
  refine ⟨(direct "a.o" (by simp [entries])).2.2.1,
    (direct "b.o" (by simp [entries])).2.2.1,?_,?_⟩
  · rw [← PC.one_is]; exact rx
  · rw [← LinkShared.Run.two_is]; exact ry

/-- Observe the actual batch before selection. Numbering, original bytes
and the undefined PC32 reference all refer to the same two objects. -/
theorem Batch.ordered (h : Batch d) :
    ∃ x y : SystemLink.ObjectFile,
      (System.openInputs reader src.files : Snapshot _).run d = .ok [.object x,.object y] ∧
      numbered [x.path,y.path] = [("a.o",0),("b.o",0)] ∧
      x.bytes = PC.first ∧ y.bytes = second ∧
      x.sections[1]!.relocs = #[⟨3,2,2,-4,none,none⟩] ∧
      x.symbols[2]!.name = "f" ∧ x.symbols[2]!.location = .undefined ∧
      y.symbols[1]!.name = "f" ∧ y.symbols[1]!.location = .inside 1 := by
  refine ⟨PC.a,b,h.opened,?_,PC.one_is,LinkShared.Run.two_is,rfl,rfl,rfl,rfl,rfl⟩
  change numbered (["a.o"] ++ ["b.o"]) = _
  rw [SystemLink.Stages.Chosen.numbered_snoc]
  rw [show ["a.o"] = [] ++ ["a.o"] from rfl,SystemLink.Stages.Chosen.numbered_snoc]
  simp [show numbered [] = [] from rfl]

theorem positive : Batch PC.files := Raw.batch ⟨rfl,rfl,rfl,rfl⟩

#print axioms Raw.batch
#print axioms exactReads
#print axioms Batch.ordered
#print axioms positive
end LinkReference.Equivalence.DriverOpenPair
