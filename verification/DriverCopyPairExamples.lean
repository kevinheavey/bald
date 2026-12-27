import DriverCopyPair
import DriverPositiveExample

/-! The GNU static PC32 pair, with the original object file offsets.
The caller and callee share one replay of the nine-byte text region. -/
namespace DriverCopyPair.Examples
open LinkReference LinkReference.Equivalence SystemLink SystemLink.Meaning
open DriverPositiveExample.PC DriverCopyGaps
open DriverRouteEvidence.Witness (args)
open LinkShared (second)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

/-- Enumerate every nonempty retained contribution and the writer's
entire field list. The two BSS contributions have no bytes. -/
theorem layout :
    (case.present.filterMap fun (i,base) =>
      if (case.data i).size = 0 then none else
        some (i,case.program.atoms[i]!.file,(case.data i).index,
          base,image.layout.offsets[i]!, (case.data i).size)) =
      [(0,0,1,0x401000,4096,8),(1,0,3,0x402000,8192,1),
       (3,1,1,0x401008,4104,1),(4,1,2,0x402001,8193,1)] ∧
    (image.fields.toList.map fun f =>
      (f.atom,f.reloc.code,f.reloc.offset,f.rule,f.value)) = [(0,2,3,pc32,1)] := by
  constructor <;> decide_cbv

private theorem replay : Replay case (joined (case.data 0) (case.data 3)) 4096 3 := by
  have text : (joined (case.data 0) (case.data 3)).data =
      ⟨#[72,141,5,0,0,0,0,195,195]⟩ := by kernel_rfl
  have size : (joined (case.data 0) (case.data 3)).size = 9 := by kernel_rfl
  refine ofStores (b := ⟨Array.replicate 9 255⟩) (q := 0) (v := 1) (later := [])
    (by rw [text,size]; rfl) (by rw [size]; decide) (by rw [size]; decide)
    (by decide +kernel) ?_ (by simp)
  rw [text,size]
  change file.extract 4096 4105 = _
  rw [file_extract]
  decide_cbv

def AllBytes (out : ByteArray) : Prop :=
  Retained out first 4096 64 8 [(3,4)] ∧
  Retained out second 4104 496 1 [] ∧
  Retained out first 8192 72 1 [] ∧
  Retained out second 8193 497 1 []

theorem openedBytes : AllBytes case.bytes := by
  have text := pair (raw := first) (other := second) (q := 64) (r := 496) replay
    (by decide +kernel) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  refine ⟨text.1,text.2,?_,?_⟩
  · refine clean (d := (case.data 1).data) (by kernel_rfl) (by kernel_rfl) ?_
    change file.extract 8192 8193 = _
    rw [file_extract]
    decide_cbv
  · refine clean (d := (case.data 4).data) (by kernel_rfl) (by kernel_rfl) ?_
    change file.extract 8193 8194 = _
    rw [file_extract]
    decide_cbv

/-- Transfer through the static reader to the bytes returned for the
literal driver invocation. No loader write can undo the comparison. -/
theorem returned :
    referenceFor (.driver "ld.bfd") files args = some own ∧
    File.open own places.startup = .ok opened ∧
    opened.view.writes own = [] ∧ AllBytes own := by
  have empty : places.startup = some ((places.startup.getD (0,0)).1,
      (places.startup.getD (0,0)).1) := by decide_cbv
  have h := opens_own
  rw [empty] at h
  obtain ⟨bytes,_,quiet,_⟩ := DriverNoChangeBytes.reader h
  rw [bytes] at quiet
  exact ⟨bfd.2.1,opens_own,quiet,bytes ▸ (show AllBytes opened.bytes from openedBytes)⟩

private theorem actual : file.extract 4096 (4096+8) = ⟨#[72,141,5,1,0,0,0,195]⟩ := by
  rw [file_extract]
  decide_cbv

/-- Replace any one of the eight caller bytes by 0xff. This changes
every candidate, including the last three bytes of the displacement.
The gap comparison must reject both neighbors at 4098 and 4103. -/
theorem controls (i : Nat) (lt : i < 8) :
    Retained (LinkRoutes.store own (4096+i,255)) first 4096 64 8 [(3,4)] ↔
      4099 ≤ 4096+i ∧ 4096+i < 4103 := by
  have diff : own.data[4096+i]? ≠ some 255 := by
    rw [← file_is,slice (by rfl) actual lt]
    exact (show ∀ j : Fin 8, (#[72,141,5,1,0,0,0,195] : Array UInt8)[j.val]? ≠ some 255
      by decide +kernel) ⟨i,lt⟩
  have room : 4096+i < own.size := by
    rw [← file_is,file_size]
    have h : length = 8544 := by kernel_rfl
    omega
  rw [edit_iff returned.2.2.2.1 lt room diff]
  simp only [SectionMeans.Covered,List.mem_singleton,exists_eq_left]
  omega

/-- The unedited output itself refutes copying the entire source.
The original zero at a.o + 67 has become one. -/
theorem needsField : ¬ Retained own first 4096 64 8 [] := by
  intro h
  obtain ⟨v,out,src⟩ := h 3 (by decide) (by simp [SectionMeans.Covered])
  rw [← file_is,slice (by rfl) actual (show 3 < 8 by decide)] at out
  have neq : (#[72,141,5,1,0,0,0,195] : Array UInt8)[3]? ≠ first.data[64+3]? := by
    decide +kernel
  exact neq (out.trans src.symm)

#print axioms controls
#print axioms needsField
#print axioms layout
#print axioms openedBytes
#print axioms returned
end DriverCopyPair.Examples
