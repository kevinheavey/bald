import DriverStaticOpenFinish
import DriverProductionOutcomeControl

/-! Specialize the last call of the static driver only at settings
without a build ID. The projection from BaldStage.Settings is .finish.
The driver keeps its original implementation for other invocations. -/
namespace DriverProductionOutcome
open LinkReference.Equivalence Control_bald_output_build_id

/-- The missing BuildIdRequest.build_id arm calls whole on &[u8].
Digest recording through that shared borrow leaves the image intact.
Require the actual returning path even for an empty output. -/
def noId (b : ByteArray) : Option ByteArray := do
  let [0,111,112,113] ← walk fn_write (fun _ => .other) 4 0 | none
  DriverIdentifyCall.call none b

theorem noId_eq (b : ByteArray) : noId b = some b := by
  unfold noId
  rw [noDescriptor.1]
  rfl

variable {i : Between} (c : LinkRoutes.Calls i.types) (options : i.Settings → LinkFinish.Options)

/-- In layout-bin a missing build_id remains missing under filter and
the metadata constructor's option match. The output writer's NOBITS
filter and descriptor map cannot introduce a request either. -/
def route : LinkRoutes.Calls i.types :=
  { c with identify := fun s b =>
      if (options s).buildId.isNone then noId b else c.identify s b }

local notation "driver" => route c options

theorem disabled (x : LinkRoutes.Program i.types) (off : (options x.settings).buildId = none)
    (l : i.Sections × i.Addresses) (b : ByteArray) :
    (driver).identify x.settings b = (DriverStaticOpenFinish.disabled c).identify x.settings b ∧
    (driven driver).finish x l b = some b ∧ LinkFinish.Extends b b := by
  have same : (driver).identify x.settings b = some b := by
    change (if (options x.settings).buildId.isNone then noId b else c.identify x.settings b) = _
    rw [off]
    exact noId_eq b
  exact ⟨same,same,.inl rfl⟩

/-- Selection, scanning and placement supply the inputs of this write.
No opening, header readback or successful finish is assumed. A writer
failure stops before identification and hence before publication. -/
theorem lastCall {files args x t l}
    (chosen : (driven driver).select files args = some x)
    (scanned : (driven driver).scan x = some t)
    (placed : (driven driver).place x t = some l)
    (off : (options x.settings).buildId = none) :
    LinkRoutes.Stage.link driver files args = (driven driver).write x t l := by
  rw [← driven_link]
  simp only [Pipeline.link, chosen, Option.bind_eq_bind, Option.bind_some, scanned, placed]
  cases (driven driver).write x t l with
  | none => rfl
  | some b => exact (disabled c options x off l b).2.1

#print axioms noId_eq
#print axioms disabled
#print axioms lastCall
end DriverProductionOutcome
