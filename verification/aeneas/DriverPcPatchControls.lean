import DriverPcPatch
import DriverFieldTransferControls

/-! Exercise the actual loop with the caller's one RELA. A copy alone
leaves the placeholder, even though its size and location are correct. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open DriverFieldTransfer.Controls DriverProductionPublish LinkRoutes

namespace DriverPcPatch.Controls

attribute [local instance] DriverFieldTransfer.Controls.instForeignCallsUnit_driverFieldTransferControls
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def table : bald_reloc_records.Relocations :=
  .Full (Slice.from [record] (by simp; scalar_tac))

theorem liveLoop (M I : Bool) :
    ∃ u, Executed M I lookup sec () src table 0#usize 1#usize record 0x401008#u64 u ∧
      u.val = resultBytes ∧
      ∀ (p : Nat) (b : ByteArray), p+8 ≤ b.size →
        write b (DriverWriters.emit p (LinkBytes.bytes u.val).data.toList) =
          write b (contribution p src (fieldPiece 3 u)) := by
  have read : table.at 0#usize = ok record := by
    have get {T : Type} (s : Slice T) :
        core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s 0#usize = ok s.val[0]? := rfl
    simp only [table,bald_reloc_records.Relocations.at,bald_reloc_records.Relocations.get,get,
      Slice.from_val,List.getElem?_cons_zero,bind_ok,core.option.Option.copied,
      core.option.Option.expect,Result.ofOption]
  obtain ⟨u,h⟩ := fallback M I src settled ordinary (stop := 1#usize) read rfl
    decoded.1 decoded.2 (by simp [record,sec]) (by rw [UScalar.size_def]; simp [sec,src]; scalar_tac)
    (by simp [record,src,sec]) (by simp [src]; scalar_tac) (by decide +kernel)
  have stores := h.writes
  rw [localIndex] at stores
  refine ⟨u,h,?_,fun _ _ room => sameWrite stores room⟩
  rw [h.bytes,localIndex]
  rfl

theorem copyOnly :
    write (zeros 9) (DriverWriters.emit 1 (LinkBytes.bytes src.val).data.toList) ≠
      write (zeros 9) (DriverWriters.emit 1 (LinkBytes.bytes resultBytes).data.toList) := by
  intro eq
  have bad := congrArg (fun b : ByteArray => b.data[4]?) eq
  change some (0 : UInt8) = some 1 at bad
  contradiction

#print axioms liveLoop
#print axioms copyOnly
end DriverPcPatch.Controls
