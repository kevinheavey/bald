import DriverPositiveExampleNumber

/-! Check the last stage on both sparse files, including its returned bytes. -/
namespace LinkReference.Equivalence.DriverPositiveExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SystemLink.Meaning
open DriverRouteEvidence.Witness (args stateOf j1 job_ given plugged words src o1)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

-- Evaluation rules for the input literals and the last reader.
open LinkShared.Run (oneNumber two twoNumber two_bytes)
theorem one_get (p : Nat) : LinkShared.Run.one.get! p = UInt8.ofNat (oneNumber >>> (8*p) % 256) := by rw [SparseFile.get_byte,LinkShared.Run.one_bytes]
theorem two_get (p : Nat) : two.get! p = UInt8.ofNat (twoNumber >>> (8*p) % 256) := by rw [SparseFile.get_byte,two_bytes]
theorem one_extract (i j : Nat) : LinkShared.Run.one.extract i j = ⟨((List.range (min j LinkShared.Run.one.size - i)).map fun k => UInt8.ofNat (oneNumber >>> (8*(i+k)) % 256)).toArray⟩ := SparseFile.number_extract LinkShared.Run.one_bytes i j
theorem two_extract (i j : Nat) : two.extract i j = ⟨((List.range (min j two.size - i)).map fun k => UInt8.ofNat (twoNumber >>> (8*(i+k)) % 256)).toArray⟩ := SparseFile.number_extract two_bytes i j
attribute [cbv_eval] one_get two_get one_extract two_extract
without_lets reread of LinkFinish.Image.read

without_lets redecode of LinkEdit.decode
theorem reads_plain (b : ByteArray) : LinkFinish.Image.read b = reread b := congrFun reread_is b
theorem decodes_plain (b : ByteArray) : LinkEdit.decode b = redecode b := congrFun redecode_is b
attribute [cbv_opaque] LinkFinish.Image.read LinkEdit.decode
attribute [cbv_eval] reads_plain decodes_plain

both_examples
evaluated ran : ResultOf LinkFinish.Outcome := (SystemLink.Finish.stage j1.finish image).run Command.fixedBytes file
theorem runs : ∃ y, (SystemLink.Finish.stage j1.finish image).run Command.fixedBytes own = .ok y ∧ y.file = own := by
  rw [← file_is,ran_is]
  unfold ran
  exact ⟨_,rfl,rfl⟩

end_examples
end LinkReference.Equivalence.DriverPositiveExample
