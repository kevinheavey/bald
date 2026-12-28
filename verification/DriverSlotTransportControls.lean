import DriverSlotTransport
import DriverGrowthChoiceExample

/-! Exercise the quantified sound field on the unexcused two-object command.
The scan and writer observations here are a model, not a Rust execution. -/
namespace LinkReference.Equivalence.DriverSlotTransport.Controls
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverPositiveExample.PC (program files bfd)
open DriverRouteEvidence.Witness (args)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def report (p : Selection) : Chosen :=
  { files := (Chosen.units p).toList, kept := .ofList (DriverNoClones.rows p) }

private def marks (x : Chosen) (q : Selection) (s : Section) :=
  Live.candidate q.link.source s.1 s.2 && x.keeps q s

private def model : Meanings Chosen Slots SystemLink.Meaning.Places where
  invocation := .driver "ld.bfd"
  on fs argv := fs = files ∧ argv = args
  knows x q k := x = report q ∧ k = marks x q
  slots := id
  changes _ s n := s == (0,1) && n == 0
  places _ l := l

private noncomputable def pipeline : Pipeline Chosen Slots SystemLink.Meaning.Places where
  select _ _ := some (report program)
  scan _ := some {}
  place _ _ := none
  write _ _ _ := none
  finish _ _ _ := none

private theorem slice : Slice program := by
  have h := DriverGrowthChoice.Example.unchanged.1
  have objects : (program.link.source.files.toList.all fun f =>
      !Chosen.added f && f.comdats.isEmpty) = true := by kernel_rfl
  simp only [List.all_eq_true,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_iff] at objects
  exact ⟨by kernel_rfl,h.selected.numbered,
    ⟨by kernel_rfl,by kernel_rfl,fun f hf => objects f (Array.mem_toList_iff.mpr hf),h.plain⟩,
    by kernel_rfl⟩

private theorem unique {inv : Invocation} {fs : CoreLink.Files} {argv : List String}
    {p q : Selection} (left : AsksSystemFor inv fs argv p) (right : AsksSystemFor inv fs argv q) :
    p = q := by
  obtain ⟨⟨_,_,a,_,_,_,_⟩,_,run,_,_⟩ := left
  obtain ⟨⟨_,_,b,_,_,_,_⟩,_,other,_,_⟩ := right
  cases Except.ok.inj (a.symm.trans b)
  exact Except.ok.inj (run.symm.trans other)

private theorem observed (p : Selection) (x : Chosen) (k : Section → Bool)
    (_ : Slice p) (known : model.knows x p k) :
    ∃ c, DriverGrowthChoice.Reports model x c ∧ DriverNoClones.Report p c := by
  refine ⟨x,?_,?_⟩
  · intro q kept knows f n cand
    rw [knows.2]
    simp [marks,cand]
  · rw [known.1]
    refine ⟨rfl,rfl,rfl,?_⟩
    simp [report,Std.HashSet.mem_ofList]

theorem claim : ScanClaim pipeline model := by
  refine ⟨sound pipeline model ?_ observed,fun _ _ _ _ _ _ _ => .inl rfl⟩
  rintro fs argv p ⟨⟨rfl,rfl⟩,asks,_⟩
  rw [unique asks bfd.1]
  exact slice

private theorem choice :
    Chose model files args program [] (marks (report program) program) (report program) := by
  refine ⟨⟨⟨rfl,rfl⟩,bfd.1,?_⟩,rfl,?_⟩
  · change (referenceFor (.driver "ld.bfd") files args).isSome = true
    rw [bfd.2.1]
    rfl
  · rw [DriverGrowthChoice.Example.unchanged.1.identity]
    exact ⟨rfl,rfl⟩

theorem live :
    ¬ Excused program ∧ marks (report program) program (0,1) = true ∧
    model.changes (report program) (0,1) 0 = true ∧
    Slots.Enough (program.grown []) {} (model.changes (report program))
      (marks (report program) program) := by
  refine ⟨bfd.2.2,?_,rfl,claim.sound _ _ _ _ _ _ {} choice rfl⟩
  have bound : 0 < program.atoms.size := by decide +kernel
  have pos : DriverNoGrowth.position program.atoms[0] = (0,1) := by rfl
  obtain ⟨c,obs,rows⟩ := observed program (report program) _ slice
    (show model.knows (report program) program (marks (report program) program) from ⟨rfl,rfl⟩)
  have h := (DriverGrowthChoice.same choice (DriverGrowthChoice.selectedFor choice
    slice.off slice.numbered) slice.regular.plain obs).1
  exact h.all_kept slice.regular rows (DriverNoGrowth.mem_sections.mpr
    ⟨_,Array.getElem_mem bound,pos⟩)

/-- Dropping the use would make Enough vacuous, but loses the actual Chose. -/
theorem dropped :
    Slots.Enough (program.grown []) {} (model.changes (report program)) (fun _ => false) ∧
    ¬ Chose model files args program [] (fun _ => false) (report program) := by
  refine ⟨fun _ _ h => Bool.noConfusion h,?_⟩
  intro wrong
  have known := wrong.knows
  rw [DriverGrowthChoice.Example.unchanged.1.identity] at known
  exact Bool.noConfusion ((congrFun known.2 (0,1)).trans live.2.1)

/-- Keep both writer observations fixed and change just the target symbol.
A true change bit cannot replace the missing resolver slot. -/
private noncomputable def resolver : Selection :=
  let l := program.link
  let src := l.source
  {program with link := {l with source := {src with files := src.files.modify 1 fun f =>
    {f with symbols := f.symbols.modify 1 fun sym => {sym with kind := 10}}}}}

private theorem bound : 0 < resolver.atoms.size := by decide +kernel

theorem rejected :
    ¬ Slice resolver ∧
    ¬ Slots.Enough resolver {} (model.changes (report program)) (marks (report program) program) := by
  constructor
  · have bad : DriverNoSlotPC.covers resolver (fun _ => true) = false := by kernel_rfl
    exact fun h => Bool.noConfusion (bad.symm.trans h.directRows)
  · intro ok
    have pos : DriverNoGrowth.position (getElem resolver.atoms 0 bound) = (0,1) := by rfl
    have kept := live.2.1
    rw [← pos] at kept
    have row : 0 < (Slots.source resolver (getElem resolver.atoms 0 bound)).relocs.size := by decide +kernel
    have bad : Slots.serves resolver {} (model.changes (report program)) (getElem resolver.atoms 0 bound) 0 =
        false := by
      change Slots.addressed resolver {} (resolver.link.key 0 2) = false
      simp only [Slots.addressed,Slots.stands,Std.HashSet.contains_empty,Std.HashMap.getElem?_empty]
      kernel_rfl
    exact Bool.noConfusion (bad.symm.trans (ok _ (Array.getElem_mem bound) kept 0 row))

#print axioms rejected
#print axioms claim
#print axioms live
#print axioms dropped
end LinkReference.Equivalence.DriverSlotTransport.Controls
