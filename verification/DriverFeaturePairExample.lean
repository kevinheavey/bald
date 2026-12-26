import DriverFeaturePair
import DriverStaticOpenFinishExample
import DriverGnuDomainPositive

/-! The positive GNU PC32 command and the file replayed by the static
driver fixture. The conflicting selection changes only the forced mask. -/
namespace DriverFeaturePair
open LinkReference.Equivalence SystemLink SystemLink.Meaning
open DriverPositiveExample.PC
open DriverRouteEvidence.Witness (args)
open DriverStaticOpenFinish (disabled)
open DriverStaticOpenFinish.Example (calls replay headers rows_is)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

/-- Keep the feature word paired with the bytes of each selected input. -/
theorem inputs_plain :
    program.link.source.files.toList.map (fun obj => (obj.bytes,obj.features)) =
      [(first,0),(LinkShared.second,0)] := by
  rw [← one_is,← LinkShared.Run.two_is]
  kernel_rfl

theorem plain : ∃ obj ∈ program.link.source.files, obj.features = 0 := by
  have mem : (first,0) ∈ program.link.source.files.toList.map
      (fun obj => (obj.bytes,obj.features)) := by rw [inputs_plain]; exact List.mem_cons_self
  obtain ⟨obj,inside,pair⟩ := List.mem_map.mp mem
  exact ⟨obj,by simpa using inside,congrArg Prod.snd pair⟩

theorem unforced : program.options.forced = 0 := by kernel_rfl

/-- Check the actual ELF64 table, including every non-load header. -/
theorem noProperty : NoProperty file := by
  have forms : ∀ r ∈ LinkReference.loads file,
      (r.segment.kind = 1 ∧ (r.flags = 4 ∨ r.flags = 5 ∨ r.flags = 6)) ∨
      (r.segment.kind = 0x6474e551 ∧ r.flags = 6) := by
    rw [rows_is]
    decide
  apply ofRows (n := (LinkReference.loads file).length) (exec := false) headers
  intro r mem
  exact (forms r mem).imp_right Or.inl

theorem read : File.open file places.startup = .ok opened := by
  rw [file_is]
  exact opens_own

theorem evidence : DriverGNUProperties.Evidence file opened.view 0 :=
  .absent (missing read noProperty)

theorem processor : case.promised = some 0 ∧ case.featured = true := by
  rw [← case_is]
  exact ⟨DriverGNUProperties.Evidence.promised evidence,
    (featured_iff read noProperty program [] plain).mpr unforced⟩

/-- The raw driver request, reference, replay and loader all use the
same file with the live displacement at .text + 3. -/
theorem positive :
    DriverGnuDomain.Domain files args ∧
    referenceFor (.driver "ld.bfd") files args = some file ∧
    LinkRoutes.Stage.link (disabled calls) files args = some file ∧
    Relr.Elf.number file 16 2 = 2 ∧ Relr.Elf.number file 4099 4 = 1 ∧
    File.open file places.startup = .ok opened ∧
    DriverGNUProperties.Evidence file opened.view 0 ∧
    case.promised = some 0 ∧ case.featured = true := by
  obtain ⟨member,_,ref,_⟩ := DriverGnuDomain.positive
  obtain ⟨ran,_,kind,patched,_⟩ := replay
  exact ⟨member,by rw [file_is]; exact ref,ran,kind,patched,read,evidence,processor⟩

noncomputable def force (bits : Nat) : Selection :=
  {program with options := {program.options with forced := bits}}

/-- In particular both IBT and SHSTK contradict these bytes, even if
the linker is allowed to choose completely different places. -/
theorem forced_conflict (bits : Nat) (nonzero : bits ≠ 0) :
    (Case.mk ((force bits).grown []) places opened).featured = false ∧
    ¬ Means (force bits) file := by
  refine ⟨?_,conflict noProperty (force bits) nonzero⟩
  exact Bool.eq_false_iff.mpr fun ok =>
    nonzero ((featured_iff read noProperty (force bits) [] plain).mp ok)

/-- The unmodified mask has a full meaning witness. Changing just that
mask loses every witness, including for IBT (1) and SHSTK (2). -/
theorem means_iff (bits : Nat) : Means (force bits) file ↔ bits = 0 := by
  constructor
  · intro right
    apply Classical.byContradiction
    intro ne
    exact (forced_conflict bits ne).2 right
  · rintro rfl
    have same : force 0 = program := by
      unfold force
      rw [← unforced]
    rw [same]
    exact ⟨[],places,opened,rfl,read,by rw [case_is]; exact all_right⟩

#print axioms processor
#print axioms positive
#print axioms forced_conflict
#print axioms means_iff
end DriverFeaturePair
