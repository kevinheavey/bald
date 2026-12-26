import DriverGrowthChoice
import DriverPositiveExample
import DriverNoSlotPC

/-! Nonvacuity on the unexcused ld.bfd PC32 command. The report is a model
of kept bits for the two real objects. No production selection is assumed. -/
namespace LinkReference.Equivalence.DriverGrowthChoice.Example
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverPositiveExample.PC (program files bfd selected one)
open DriverRouteEvidence.Witness (args)
open DriverNoGrowth (Numbered Frameless)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def report : Chosen := {
  files := [("a.o",0),("b.o",0)]
  kept := .ofList [(("a.o",0),1),(("a.o",0),3),(("a.o",0),4),
    (("b.o",0),1),(("b.o",0),2),(("b.o",0),3)] }

/-- Outside the domain of candidates the model deliberately returns true. -/
private def marks (c : Chosen) (p : Selection) (s : Section) :=
  !Live.candidate p.link.source s.1 s.2 || c.keeps p s

private def model : Meanings Chosen Slots SystemLink.Meaning.Places where
  invocation := .driver "ld.bfd"
  on fs argv := fs = files ∧ argv = args
  knows c q k := q.link.source.files.toList.map (·.bytes) = [one,LinkShared.Run.two] ∧
    k = marks c q
  slots := id
  changes _ _ _ := false
  places _ l := l

private theorem choice : Chose model files args program [] (marks report program) report := by
  refine ⟨⟨⟨rfl,rfl⟩,bfd.1,?_⟩,rfl,selected,rfl⟩
  change (referenceFor (.driver "ld.bfd") files args).isSome = true
  rw [bfd.2.1]
  rfl

private theorem records : Reports model report report := by
  intro q k known f n cand
  rw [known.2]
  simp [marks,cand]

private theorem headers : Numbered program.link.source ∧ Frameless program.link.source := by
  have rows : ((Live.places program.link.source).all fun (f,n) =>
      let d := Live.at' program.link.source f n
      d.index == n && !Frames.named d) = true := by kernel_rfl
  simp only [List.all_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at rows
  exact ⟨fun f n cand => (rows (f,n) ((Live.mem_places _).mpr (Live.candidate_place cand))).1,
    fun f n cand => (rows (f,n) ((Live.mem_places _).mpr (Live.candidate_place cand))).2⟩

theorem unchanged : Same program [] (marks report program) report ∧ ¬ Excused program :=
  ⟨(same choice (selectedFor choice (by kernel_rfl) headers.1) headers.2 records).1,bfd.2.2⟩

private theorem regular : DriverNoClones.Regular program := by
  have objects : (program.link.source.files.toList.all fun f =>
      !Chosen.added f && f.comdats.isEmpty) = true := by kernel_rfl
  simp only [List.all_eq_true,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_iff] at objects
  exact ⟨by kernel_rfl,by kernel_rfl,fun f hf => objects f (Array.mem_toList_iff.mpr hf),headers.2⟩

private theorem units : Chosen.units program = #[("a.o",0),("b.o",0)] := by
  have paths : (program.link.source.files.map (·.path)).toList = ["a.o","b.o"] := by kernel_rfl
  rw [Chosen.units,paths]
  simp [Chosen.numbered,Std.HashMap.getD_insert]

private theorem rows : DriverNoClones.Report program report := by
  refine ⟨by rw [units]; rfl,rfl,rfl,?_⟩
  have list : DriverNoClones.rows program = [(("a.o",0),1),(("a.o",0),3),(("a.o",0),4),
      (("b.o",0),1),(("b.o",0),2),(("b.o",0),3)] := by
    simp only [DriverNoClones.rows,Chosen.called,units]
    kernel_rfl
  rw [list]
  simp [report,Std.HashSet.mem_ofList]

/-- The one use survives, with its input offset, symbol and addend. -/
theorem live :
    ((report.uses (program.grown [])).map fun (f,r) => (f,r.offset,r.code,r.symbol,r.addend)) =
      [(0,3,2,2,-4)] ∧
    Slots.Enough (program.grown []) {} (fun _ _ => false) (marks report program) := by
  constructor
  · rw [unchanged.1.all_uses regular rows]
    kernel_rfl
  · apply (unchanged.1.all_enough regular rows _ _).mpr
    exact DriverNoSlotPC.noSlots (by kernel_rfl)

/-- The same Chose cannot supply the correspondence for a report missing
the source section. Even the right report disagrees at the null section. -/
theorem controls :
    ¬ Reports model report {} ∧ marks report program (0,0) ≠ report.keeps program (0,0) := by
  constructor
  · intro wrong
    have bound : 0 < program.atoms.size := by decide +kernel
    have pos : DriverNoGrowth.position program.atoms[0] = (0,1) := by rfl
    have cand : Live.candidate program.link.source 0 1 = true := by
      have src := (unchanged.1.selected.source _ (Array.getElem_mem bound)).1
      rwa [(Prod.mk.inj pos).1,(Prod.mk.inj pos).2] at src
    have eq := wrong program (marks report program) ⟨selected,rfl⟩ 0 1 cand
    have path : program.link.source.files[0]!.path = "a.o" := by kernel_rfl
    simp [marks,cand,Chosen.keeps,Chosen.keepsIn,units,path,report,Std.HashSet.contains_ofList] at eq
  · have no : Live.candidate program.link.source 0 0 = false := by kernel_rfl
    have path : program.link.source.files[0]!.path = "a.o" := by kernel_rfl
    simp [marks,no,Chosen.keeps,Chosen.keepsIn,units,path,report,Std.HashSet.contains_ofList]

#print axioms unchanged
#print axioms live
#print axioms controls

end LinkReference.Equivalence.DriverGrowthChoice.Example
