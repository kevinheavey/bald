import DriverNamedBytesCommit
import DriverCommittedFieldControls

/-! A pre-existing unrelated name and two different writer results.
Only the selected write can appear at the fresh destination. -/
namespace DriverNamedBytes.Controls
open LinkReference.Equivalence LinkRoutes DriverProductionOutcome
open DriverCommittedField.Controls DriverPositiveExample Aeneas.Std
open DriverRouteEvidence.Witness (args types)

private def initialDisk : Publish.Disk :=
  fun path => if path = "keep" then some ByteArray.empty else none

local notation "writer" => route (i := types) (calls ⟨[(0,7)],[]⟩) options

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem publication :
    let result := Stage.link writer PC.files args
    (∃ out, run initialDisk "tmp" "out" false 1#u64 true result = some out ∧
      out "tmp" = none ∧ out "keep" = some ByteArray.empty ∧
      out "out" = (driven writer).write program () ((),()) ∧
      out "out" ≠ (driven (calls ⟨[(0,8)],[]⟩)).write program () ((),())) ∧
    run initialDisk "tmp" "out" false 1#u64 false result = none ∧
    run initialDisk "tmp" "out" true 1#u64 true result = none := by
  intro result
  have chosen : (driven writer).select PC.files args = some program := rfl
  have scanned : (driven writer).scan program = some () := rfl
  have placed : (driven writer).place program () = some ((),()) := rfl
  have off : (options program.settings).buildId = none := rfl
  have ok := (criterion (i := types) (calls ⟨[(0,7)],[]⟩) options (fun _ => "out")
    (fun _ => false) chosen scanned placed off (working := "tmp") (fs := initialDisk)
    (by decide) rfl 1#u64 true).2.mpr ⟨rfl,.inl rfl,rfl⟩
  obtain ⟨out,done⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨_,_,gone,frame,same,_⟩ := commit (i := types) (calls ⟨[(0,7)],[]⟩) options
    (fun _ => "out") (fun _ => false) chosen scanned placed off
    (fun _ h => Option.some.inj h.symm) (by decide) rfl done
  refine ⟨⟨out,done,gone,frame "keep" (by decide) (by decide),same,?_⟩,
    refused _ _ _ _ _ _ _ (.inr (.inr rfl)),
    refused _ _ _ _ _ _ _ (.inr (.inl ⟨rfl,by decide⟩))⟩
  intro other
  have diff : (7 : UInt8) = 8 :=
    congrArg (fun b : ByteArray => b.data[0]?) (Option.some.inj (same.symm.trans other))
      |> Option.some.inj
  contradiction

#print axioms publication
end DriverNamedBytes.Controls
