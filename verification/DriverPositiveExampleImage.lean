import DriverPositiveExampleBoth

/-! Scan, lay out and write both ET_EXEC files using the checked sparse writer. -/
section
reach directory from SystemLinkWrite in SystemLink.Image
private abbrev outputDirectory := directory
end

namespace LinkReference.Equivalence.DriverPositiveExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SystemLink.Meaning
open DriverRouteEvidence.Witness (args stateOf j1 job_ given plugged words src o1)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

both_examples
reach body fileHeader segmentTable from SystemLinkWrite in SystemLink.Image
open SystemExample (filled_is bytesOf write_plain)
evaluated early_ : ResultOf Unit := SystemLink.early fate atoms
evaluated scanned : ResultOf SystemLink.Plan := SystemLink.Plan.scan fate.options fate.link atoms.toArray
open SystemExample (planOf)
evaluated plan : SystemLink.Plan := planOf scanned
evaluated built : ResultOf SystemLink.Image := SystemLink.Image.build plan
noncomputable def image : SystemLink.Image := match built with | .ok x => x | .error _ => {plan := plan,tables := default,layout := default,callAt := {},resolverAt := {},copyOffsets := #[]}
evaluated loaded : ResultOf ByteArray := SystemExample.filled image
evaluated inner : ByteArray := bytesOf loaded
theorem bodies : body image = .ok inner := by rw [filled_is,loaded_is,← inner_is]; rfl
-- The header uses the offset of the same directory whose bytes form the tail.
evaluated directoryData : ByteArray × Nat := outputDirectory image
evaluated headBytes : ByteArray := fileHeader image directoryData.2 ++ segmentTable image
noncomputable abbrev lead : ByteArray := headBytes
theorem lead_is : fileHeader image (outputDirectory image).2 ++ segmentTable image = lead := by
  rw [directoryData_is]; exact headBytes_is
noncomputable abbrev tail : ByteArray := directoryData.1
theorem tail_is : (outputDirectory image).1 = tail := congrArg Prod.fst directoryData_is
evaluated headed : ResultOf ByteArray := Patch.put inner 0 lead
evaluated own : ByteArray := bytesOf headed ++ tail
evaluated hasIt : Bool := image.layout.has ".eh_frame_hdr"
theorem writes : image.write = .ok own := by
  rw [write_plain image (hasIt_is.trans rfl) bodies]
  have leadEq := lead_is
  have tailEq := tail_is
  unfold outputDirectory at leadEq tailEq
  rw [leadEq,headed_is,tailEq]
  exact congrArg Except.ok own_is
theorem builds : SystemLink.Image.build plan = .ok image := by
  rw [built_is]; unfold image built; rfl
theorem plans : SystemLink.Plan.scan fate.options fate.link atoms.toArray = .ok plan := by rw [scanned_is,← plan_is]; rfl
theorem earlies : SystemLink.early fate atoms = .ok () := by rw [early__is]; rfl
evaluated outputSize : Nat := own.size
#print outputSize
end_examples

end LinkReference.Equivalence.DriverPositiveExample
