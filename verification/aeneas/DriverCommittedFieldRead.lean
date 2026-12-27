import DriverProductionPublishLive
import DriverProductionPublishStatic
import DriverExtent

/-! Readback at the file position of the translated share. The offset
is independent of the virtual address used for PC-relative arithmetic. -/
namespace DriverCommittedField
open DriverFieldTransfer.Controls Aeneas Aeneas.Std Result
open LinkRoutes DriverJobJoin DriverProductionPublish DriverSharedDispatch
open bald_output_apply_x86_64_section

attribute [local instance] DriverFieldTransfer.Controls.instForeignCallsUnit_driverFieldTransferControls

def Field (p : Nat) (b : ByteArray) : Prop :=
  p+8 ≤ b.size ∧ Relr.Store.read (Relr.Elf.bytes b) (p+3) 4 = [1,0,0,0] ∧
    Relr.Elf.number b (p+3) 4 = 1

/-- Relate a returned slice to the PC32 equation by determinism of row.
No expected bytes are required of the caller. -/
theorem rowStores {M I : Bool} {u : Slice Std.U8}
    (ran : row.Section.row M false I lookup sec () false src record = ok (.Ok false,(),false,u)) :
    Apply.Stores src (fieldPiece 3 u) u ∧ u.val = resultBytes := by
  have h := pc32 M false I false src settled ordinary (r := record)
    decoded.1 decoded.2 (by simp [record,sec]) (by rw [UScalar.size_def]; simp [sec,src]; scalar_tac)
    (by simp [record,src,sec]) (by simp [src]; scalar_tac) (by decide +kernel)
  dsimp only at h
  rw [localIndex] at h
  obtain ⟨v,run,patch,writes,_⟩ := h
  have eq := ran.symm.trans run
  have same : u = v := congrArg (fun z => z.2.2.2) (Result.ok_injective eq)
  subst v
  refine ⟨writes,?_⟩
  rw [patch]
  simp only [src,Slice.from_val,UScalar.ofNatCore_val_eq]
  rfl

theorem readback {M I : Bool} {u : Slice Std.U8}
    (ran : row.Section.row M false I lookup sec () false src record = ok (.Ok false,(),false,u))
    {p n : Nat} {one : Content} {before later frames tables headers : Stores}
    (trace : one.inputs = before ++ contribution p src (fieldPiece 3 u) ++ later)
    (fits : p+8 ≤ n) (away : ∀ z ∈ later, z.1 < p ∨ p+8 ≤ z.1)
    (apart : Apart (stages one frames tables headers))
    (bounds : DriverFreshZeros.Bounded n (stages one frames tables headers))
    {ts es b} (exec : DriverAppliedJobs.applyJobs (queue one frames tables headers)
      (zeros n) ts = some (es,b)) :
    published (queue one frames tables headers) (zeros n) = .ok b.data.toList ∧
    published (stages one frames tables headers) (zeros n) = .ok b.data.toList ∧
    Field p b := by
  have size : (zeros n).size = n := by simp [zeros,ByteArray.size]
  obtain ⟨writes,result⟩ := rowStores ran
  obtain ⟨five,six,read⟩ := survives writes trace (by rw [size]; exact fits) away apart
    (by rw [size]; exact bounds) exec
  have full : b.size = n := by
    rw [(DriverAppliedJobs.barrier exec).2.1,visible_eq,DriverExtent.write_size,size]
  rw [result] at read
  have bytes : Relr.Store.read (Relr.Elf.bytes b) (p+3) 4 = [1,0,0,0] := by
    change [Relr.Elf.bytes b (p+3),Relr.Elf.bytes b (p+4),
      Relr.Elf.bytes b (p+5),Relr.Elf.bytes b (p+6)] = _
    rw [read 3 (by decide),read 4 (by decide),read 5 (by decide),read 6 (by decide)]
    rfl
  refine ⟨five,six,full.symm ▸ fits,bytes,?_⟩
  rw [Relr.Elf.number,bytes]
  rfl

#print axioms rowStores
#print axioms readback
end DriverCommittedField
