import DriverProductionPublishField
import DriverFieldTransferControls

/-! Use the existing live PC32 input. No claims about the reference
file's stored bytes are needed to run and read this job. -/
namespace DriverProductionPublish
open DriverFieldTransfer.Controls Aeneas Aeneas.Std Result
open LinkRoutes DriverJobJoin DriverSharedDispatch bald_output_apply_x86_64_section

attribute [local instance] DriverFieldTransfer.Controls.instForeignCallsUnit_driverFieldTransferControls

/-- On any sufficiently large starting file, the section writer changes
the placeholder at +3 from zero to one. Four empty jobs still join. -/
theorem live (M I : Bool) (initial : ByteArray) (fits : 4104 ≤ initial.size) :
    ∃ (u : Slice Std.U8) (ts : List (Option Nat)) (log : List Event) (out : ByteArray),
      let content : Content := ⟨contribution 4096 src (fieldPiece 3 u),[]⟩
      row.Section.row M false I lookup sec () false src record = ok (.Ok false,(),false,u) ∧
      DriverAppliedJobs.applyJobs (queue content [] [] []) initial ts = some (log,out) ∧
      history 1 log = [none] ∧
      published (stages content [] [] []) initial = .ok out.data.toList ∧
      Relr.Elf.number (LinkBytes.bytes src.val) 3 4 = 0 ∧ Relr.Elf.number out 4099 4 = 1 ∧
      ∀ c : SystemLink.Meaning.Case, c.bytes = out → c.near 0x401000 8 = some 4096 →
        FieldsWritten.Stored c 0x401000 u.val := by
  have h := pc32 M false I false src settled ordinary (r := record)
    decoded.1 decoded.2 (by simp [record,sec]) (by rw [UScalar.size_def]; simp [sec,src]; scalar_tac)
    (by simp [record,src,sec]) (by simp [src]; scalar_tac) (by decide +kernel)
  dsimp only at h
  rw [localIndex] at h
  obtain ⟨u,run,patch,writes,_⟩ := h
  obtain ⟨ts,log,out,exec,done,table,read⟩ :=
    possible (p := 4096) (initial := initial) writes fits
  have result : u.val = resultBytes := by
    rw [patch]
    simp only [src,Slice.from_val,UScalar.ofNatCore_val_eq]
    rfl
  refine ⟨u,ts,log,out,run,exec,done,table,rfl,?_,?_⟩
  · rw [result] at read
    change Relr.value [Relr.Elf.bytes out (4096+3),Relr.Elf.bytes out (4096+4),
      Relr.Elf.bytes out (4096+5),Relr.Elf.bytes out (4096+6)] = 1
    rw [read 3 (by decide),read 4 (by decide),read 5 (by decide),read 6 (by decide)]
    rfl
  · intro c file near
    refine ⟨4096,by rw [result]; exact near,?_⟩
    rw [file]
    exact read

#print axioms live
end DriverProductionPublish
