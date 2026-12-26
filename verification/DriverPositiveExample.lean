import DriverPositiveExampleReference
import DriverPositiveExampleValid

/-! Simultaneous acceptance premises for the unmodified route command and for a live PC32 use. -/
namespace LinkReference.Equivalence.DriverPositiveExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SystemLink.Meaning
open DriverRouteEvidence.Witness (args stateOf j1 job_ given plugged words src o1)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

open LinkShared.Run (two)

theorem Original.selected : DriverRouteEvidence.Witness.program.link.source.files.toList.map (·.bytes) =
    [LinkShared.Run.one,two,ByteArray.empty] := by kernel_rfl

theorem PC.selected : PC.program.link.source.files.toList.map (·.bytes) = [PC.one,two] := by kernel_rfl

theorem Original.programs : go (System.program j1) LinkShared.Run.files = .ok DriverRouteEvidence.Witness.program :=
  DriverRouteEvidence.Witness.programs

both_examples
theorem unexcused : ¬ Excused program := by
  apply required
  · -- A tentative definition can add a synthetic file with no bytes.
    intro f m
    have h : f.bytes ∈ program.link.source.files.toList.map (·.bytes) :=
      List.mem_map.mpr ⟨f,by simpa using m,rfl⟩
    rw [selected] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h
    · rw [h]; left; first | exact original | exact relocated
    · first
      | rw [h]; exact .inl other
      | rcases h with h | h
        · rw [h]; exact .inl other
        · exact .inr h
  · rw [program_is]; decide_cbv
  · rw [program_is]; decide_cbv
  · rw [program_is]; decide_cbv
  · rw [program_is]; decide_cbv
  · kernel_rfl
  · kernel_rfl

theorem asked : AsksSystemFor .gnu files args program := by
  have hands : Hands files args stateOf.job := .intro
    (show (Invocation.gnu.expand args : Snapshot _).run files = .ok words from by kernel_rfl)
    plugged (by kernel_rfl) given (by kernel_rfl)
    (by change stateOf.job.options.flavor ≠ some .lld
        rw [show stateOf.job.options.flavor = some .gnu from by kernel_rfl]; decide)
    (.inr (by rw [job_]; exact (go_is _ _).symm.trans takes))
  rw [job_] at hands
  exact .intro hands ((go_is _ _).symm.trans opens) ((go_is _ _).symm.trans programs) covers within

theorem positive : AsksSystemFor .gnu files args program ∧
    referenceFor .gnu files args = some own ∧ ¬ Excused program :=
  ⟨asked,refers,unexcused⟩
/-- The same job when called under the literal GNU driver name. -/
theorem bfd : AsksSystemFor (.driver "ld.bfd") files args program ∧
    referenceFor (.driver "ld.bfd") files args = some own ∧ ¬ Excused program := by
  have parse : (Invocation.interpret (.driver "ld.bfd") args : Snapshot _).run files = .ok stateOf := by kernel_rfl
  have hands : HandsFor (.driver "ld.bfd") files args stateOf.job :=
    .intro (words := words) (by kernel_rfl) plugged parse given (by kernel_rfl) ((Invocation.matches_iff _ _ _).mpr (by kernel_rfl))
      (.inr (by rw [job_]; exact (go_is _ _).symm.trans takes))
  rw [job_] at hands
  exact ⟨.intro hands ((go_is _ _).symm.trans opens) ((go_is _ _).symm.trans programs) covers within,
    referenceOf ((go_is _ _).trans parse),unexcused⟩

#print axioms positive
#print axioms bfd
end_examples

end LinkReference.Equivalence.DriverPositiveExample
