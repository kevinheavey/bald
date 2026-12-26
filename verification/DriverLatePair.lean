import DriverStaticLate
import DriverNoRoutines
import DriverNoResolvers
import DriverNoGotAlias
import DriverNoLibChoiceTests

/-! The live PC32 pair, before finish. Use the selection and the actual
writer result throughout, including the section directory outside the loads. -/
namespace LinkReference.Equivalence.DriverLatePair
open SystemLink.Meaning DriverOwesJoin DriverPositiveExample.PC
open DriverRouteEvidence.Witness (j1 src)
open DriverNoLibChoice (LibraryRow fromReader)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

noncomputable abbrev output : Case := ⟨program.grown [],places,opened⟩

private theorem output_eq : output = case := case_is

theorem read : File.open own output.places.startup = .ok output.file := opens_own

theorem empty : ∃ a, output.places.startup = some (a,a) := by
  refine ⟨(places.startup.getD (0,0)).1,?_⟩
  change places.startup = _
  decide_cbv

theorem startup : output.view.segments.filter (·.kind == 2) = [] ∧
    output.view.tags = [] ∧ output.view.entries = [] := by
  obtain ⟨a,bounds⟩ := empty
  have h := read
  rw [bounds] at h
  obtain ⟨segments,tags,_,entries⟩ := StaticNoDynamic.startup h
  exact ⟨segments,tags,entries rfl⟩

theorem routines : DriverNoRoutines.Absent output own := by
  apply DriverNoRoutines.Checked.absent
  refine ⟨read,startup.1,?_,?_,?_⟩
  · rw [output_eq]; decide_cbv
  · rw [output_eq]; decide_cbv
  · rw [← file_is]; decide_cbv

/-- Check every selected symbol, including those with no live use. -/
theorem ordinary : DriverNoResolvers.NoIFunc program := by
  have kinds : (program.link.source.files.toList.all fun f =>
      f.symbols.toList.all fun y => y.kind != 10) = true := by
    rw [program_is]
    decide_cbv
  simp only [List.all_eq_true,Array.mem_toList_iff,bne_iff_ne] at kinds
  exact kinds

theorem resolvers : output.resolvers = true := by
  obtain ⟨a,bounds⟩ := empty
  exact (DriverNoResolvers.startup_iff [] ordinary (w := places) bounds opens_own).mpr
    (by simp [DriverNoResolvers.NoResolverRows])

/-- Compare the probes of the two direct paths with DT_NEEDED on the
opened image. Static directory checking alone can skip the loads test. -/
theorem libraries (c : SystemLink.Stages.Chosen) :
    output.link.source.libraries = #[] ∧
    LibraryRow (fromReader files src c) output.program ∧
    output.strings 1 = (fromReader files src c).libraries.map (fun n => some (SystemLink.letters n)) ∧
    output.link.source.loads (output.strings 1) = true := by
  obtain ⟨_,_,_,_,_,_,none,unread,same,row⟩ := DriverNoLibChoice.Tests.positive c []
  have names : output.strings 1 =
      (fromReader files src c).libraries.map (fun n => some (SystemLink.letters n)) := by
    rw [Case.strings,startup.2.1,show (fromReader files src c).libraries = [] from unread]
    rfl
  exact ⟨none,row,names,by rw [names]; exact same⟩

theorem contents : DriverOwesJoin.Contents output := by
  obtain ⟨a,bounds⟩ := empty
  have direct : DriverNoSlotPC.covers output.program (fun _ => true) = true := by
    rw [output_eq]
    decide_cbv
  refine DriverNoGotAlias.contents read bounds (DriverNoGotAlias.ofCovers direct (fun _ _ => rfl))
    ?_ routines.right ?_ ?_ resolvers ?_
  all_goals rw [output_eq]
  exact ok_sections
  exact ok_edges
  exact ok_featured
  exact ok_guarded

theorem facts : StaticLate output own := by
  have selected := DriverPositiveExample.PC.programs
  rw [LinkEvaluate.go_is] at selected
  have fixed := DriverNoInterpreter.program_static (j := j1) (by kernel_rfl) selected
  refine ⟨?_,contents,empty,fixed,?_,?_,?_,.inl (emptyArrays ?_),.inl ⟨?_,?_⟩,?_,?_⟩
  all_goals rw [output_eq]
  · exact ⟨ok_listed,ok_apart,ok_required,ok_enters,ok_ranges,ok_walked,ok_headers,ok_stepped,ok_pages⟩
  all_goals decide_cbv

theorem five : Five output := facts.five read

#print axioms libraries
#print axioms routines
#print axioms resolvers
#print axioms five
end LinkReference.Equivalence.DriverLatePair
