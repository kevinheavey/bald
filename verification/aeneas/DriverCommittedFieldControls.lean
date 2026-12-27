import DriverCommittedField
import DriverRouteEvidenceWitness

/-! Consistency control using the PC32 objects, their GNU command and
the existing witness pipeline. The latter still models selection and
placement and emits only the live share. No ELF validity claim. -/
namespace DriverCommittedField.Controls
open LinkReference LinkReference.Equivalence LinkRoutes DriverProductionOutcome
open DriverProductionPublish DriverFieldTransfer.Controls Aeneas.Std Aeneas.Std.Result
open bald_output_apply_x86_64_section DriverPositiveExample
open DriverRouteEvidence.Witness (args stateOf j1 job_ given plugged words layout types)

attribute [local instance] DriverFieldTransfer.Controls.instForeignCallsUnit_driverFieldTransferControls
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem gnu : DriverRouteEvidence.CommandFacts .gnu PC.files args j1 layout ∧
    DriverRouteEvidence.Ordinary j1 layout ∧ j1.output = "out" ∧
    j1.loading.missing.fatal = false := by
  have hands : Hands PC.files args stateOf.job := .intro
    (show (Invocation.gnu.expand args : CoreLink.Snapshot _).run PC.files = .ok words from
      by kernel_rfl)
    plugged (by kernel_rfl) given (by rfl)
    (by change stateOf.job.options.flavor ≠ some .lld
        rw [show stateOf.job.options.flavor = some .gnu from by rfl]; decide)
    (.inr (by rw [job_]; kernel_rfl))
  rw [job_] at hands
  have covers := PC.covers
  simp only [SystemLink.Meaning.Covers,Bool.and_eq_true,beq_iff_eq] at covers
  exact ⟨⟨hands,PC.program.options,PC.covers,covers.1.symm⟩,
    DriverRouteEvidence.Witness.ordinary,by rfl,by rfl⟩

noncomputable def calls (one : Content) : Calls types.types :=
  { DriverRouteEvidence.Witness.stages with
    extent := fun _ _ _ _ _ => some 4104
    contents := fun _ _ _ _ _ => some one }

noncomputable def program : LinkRoutes.Program types.types :=
  ⟨(),[PC.first,LinkShared.second],(),fun _ _ => true⟩

noncomputable def initial : Publish.Disk := fun _ => none
noncomputable def options : types.Settings → LinkFinish.Options := fun _ => j1.finish

local notation "driver" => fun one => route (i := types) (calls one) options

/-- Same writer and same command. The two negative controls change
only the warning gate or the rename result at the runtime boundary. -/
theorem controls (M I : Bool) :
    ∃ u : Slice U8,
      let one : Content := ⟨contribution 4096 src (fieldPiece 3 u),[]⟩
      let result := Stage.link (driver one) PC.files args
      row.Section.row M false I lookup sec () false src record = ok (.Ok false,(),false,u) ∧
      (∃ out b, run initial "tmp" "out" false 1#u64 true result = some out ∧
        out "out" = some b ∧ Field 4096 b ∧ out "tmp" = none) ∧
      run initial "tmp" "out" true 1#u64 true result = none ∧
      run initial "tmp" "out" false 0#u64 false result = none := by
  have size : 4104 ≤ (zeros 4104).size := by simp [zeros,ByteArray.size]
  obtain ⟨u,ts,es,b,ran,exec,_,_,_,_,_⟩ := DriverProductionPublish.live M I _ size
  refine ⟨u,?_⟩
  intro one result
  have apart : Apart (stages one [] [] []) := by simp [LinkRoutes.Apart,stages,one]
  have bounds : DriverFreshZeros.Bounded 4104 (stages one [] [] []) := by
    intro t mt z mz
    simp only [stages,one,List.mem_cons,List.not_mem_nil,or_false,or_self] at mt
    rcases mt with rfl | rfl
    · exact (interval (rowStores ran).1 z mz).2
    · contradiction
  have read := (readback (before := []) (later := []) ran
    (by simp [one]) (by decide : 4096+8 ≤ 4104) (by simp) apart bounds exec).2.2
  have chosen : (driven (driver one)).select PC.files args = some program := rfl
  have scanned : (driven (driver one)).scan program = some () := rfl
  have placed : (driven (driver one)).place program () = some ((),()) := rfl
  have off : (options program.settings).buildId = none := by rfl
  have writers : Static (i := types) (calls one) program ((),()) 4104 one [] [] [] :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have all (fatal : Bool) (count : U64) (ok : Bool) :
      Delivered initial "tmp" "out" fatal count ok result b (Field 4096) :=
    deliverScheduled (c := calls one) options (fun _ => "out") (fun _ => fatal)
      chosen scanned placed off writers apart exec (by decide) rfl count ok read
  have good := all false 1#u64 true
  obtain ⟨out,done⟩ := Option.isSome_iff_exists.mp (good.2.2.1.mpr ⟨.inl rfl,rfl⟩)
  obtain ⟨bytes,shown,field,gone⟩ := good.named done
  exact ⟨ran,⟨out,bytes,done,shown,field,gone⟩,
    (all true 1#u64 true).2.2.2.1 (.inl ⟨rfl,by decide⟩),
    (all false 0#u64 false).2.2.2.1 (.inr rfl)⟩

#print axioms gnu
#print axioms controls
end DriverCommittedField.Controls
