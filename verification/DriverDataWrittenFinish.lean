import DriverDataWrittenView

/-! Run the final stage and check that it preserves the written bytes. -/
namespace LinkReference.Equivalence.DriverGnuDomain.DataWritten
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SystemLink.Meaning
open DataSplit
open DriverRouteEvidence.Witness (j1)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

without_lets reread of LinkFinish.Image.read

without_lets redecode of LinkEdit.decode
theorem reads_plain (b : ByteArray) : LinkFinish.Image.read b = reread b := congrFun reread_is b
theorem decodes_plain (b : ByteArray) : LinkEdit.decode b = redecode b := congrFun redecode_is b
attribute [cbv_opaque] LinkFinish.Image.read LinkEdit.decode
attribute [cbv_eval] reads_plain decodes_plain

evaluated ran : ResultOf LinkFinish.Outcome := (SystemLink.Finish.stage j1.finish image).run Command.fixedBytes file
theorem runs : ∃ y, (SystemLink.Finish.stage j1.finish image).run Command.fixedBytes own = .ok y ∧ y.file = own := by
  rw [← file_is,ran_is]
  unfold ran
  exact ⟨_,rfl,rfl⟩

end LinkReference.Equivalence.DriverGnuDomain.DataWritten
