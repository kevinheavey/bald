import SystemExampleWhole
import DriverWitness
import SystemExampleSlots

/-! The Lean linker links the command: every stage succeeds, also the last one, and the output is `own` (`refers`). So the command is one that the claims of the
stages speak about (`linked`), and the assumptions of the claim about a driver hold for it, with functions that pass on what the Lean linker does (`accepted`). -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run LinkReference.Equivalence
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
theorem one_get (p : Nat) : one.get! p = UInt8.ofNat (oneNumber >>> (8*p) % 256) := by rw [SparseFile.get_byte,one_bytes]
theorem two_get (p : Nat) : two.get! p = UInt8.ofNat (twoNumber >>> (8*p) % 256) := by rw [SparseFile.get_byte,two_bytes]
theorem one_extract (i j : Nat) : one.extract i j = ⟨((List.range (min j one.size - i)).map fun k => UInt8.ofNat (oneNumber >>> (8*(i+k)) % 256)).toArray⟩ := SparseFile.number_extract one_bytes i j
theorem two_extract (i j : Nat) : two.extract i j = ⟨((List.range (min j two.size - i)).map fun k => UInt8.ofNat (twoNumber >>> (8*(i+k)) % 256)).toArray⟩ := SparseFile.number_extract two_bytes i j
attribute [cbv_eval] one_get two_get one_extract two_extract
without_lets reread of LinkFinish.Image.read

without_lets redecode of LinkEdit.decode
theorem reads_plain (b : ByteArray) : LinkFinish.Image.read b = reread b := congrFun reread_is b
theorem decodes_plain (b : ByteArray) : LinkEdit.decode b = redecode b := congrFun redecode_is b
attribute [cbv_opaque] LinkFinish.Image.read LinkEdit.decode
attribute [cbv_eval] reads_plain decodes_plain
evaluated readBack : ResultOf LinkFinish.Image := LinkFinish.Image.read file
evaluated ran : ResultOf LinkFinish.Outcome := (SystemLink.Finish.stage j1.finish image).run Command.fixedBytes file
theorem runs : (SystemLink.Finish.stage j1.finish image).run Command.fixedBytes own = .ok ⟨own,some ⟨own,12314,none⟩,none⟩ := by
  rw [← file_is]; exact ran_is.trans rfl
theorem links {files : Files} {args : List String} {s : Command.State} {j : Command.Job} {x : SystemLink.Image} {stage : LinkFinish.Stage} {n : Command.Notes}
    {b : ByteArray} {y : LinkFinish.Outcome} (asked : go (Command.interpret args) files = .ok s) (kept : go s.job.retained files = .ok j)
    (prepared : go j.prepare files = .ok ⟨.system x,stage,n⟩) (made : SystemLink.Meaning.emit x n.named = .ok b)
    (ran : stage.run Command.fixedBytes b = .ok y) : reference files args = some y.file := by
  have built : (⟨.system x,stage,n⟩ : Command.Planned).build Command.fixedBytes = .ok y := by
    unfold Command.Planned.build
    change (SystemLink.Meaning.emit x n.named >>= _) = _
    rw [made]; exact ran
  unfold reference
  rw [← go_is]
  unfold Command.link
  simp only [go_bind,asked,ok_bind,kept,prepared,go_lift,built,go_pure]
  rfl
/-- The Lean linker gives this file. -/
theorem refers : reference files args = some own := by
  obtain ⟨n,plan,named⟩ := planned
  have prepared : go j1.prepare files = .ok ⟨.system image,SystemLink.Finish.stage j1.finish image,n⟩ := by
    unfold Command.Job.prepare Command.Job.prepare.system
    have k : j1.kind = .staticPie := by kernel_rfl
    rw [k]
    simp only [go_bind,plan,ok_bind,go_pure]
  have asked : go (Command.interpret args) files = .ok stateOf := (go_is _ _).trans interprets
  have kept : go stateOf.job.retained files = .ok j1 := by rw [job_]; exact kept_job
  have made : SystemLink.Meaning.emit image n.named = .ok own := by rw [named]; exact emits_means
  exact (links asked kept prepared made runs).trans rfl
private theorem succeeds : (reference files args).isSome := by rw [refers]; rfl
open SystemLink.Stages in
/-- The claims of the stages speak about this link. -/
theorem linked : Linked DriverWitness.meanings files args program := ⟨slotted,asks,succeeds⟩
/-- What `join` says for this link and the pipeline of the Lean linker: it links the command or has an excuse, and the file is right. -/
theorem joined : ((JoinWitness.own.link files args).isSome ∨ Excused program) ∧ Shows program own := by
  have all := join JoinWitness.correct
  have same : JoinWitness.own.link files args = some own := (JoinWitness.same_file ⟨slotted,asks,succeeds⟩).trans refers
  exact ⟨all.accepts files args program slotted asks succeeds,(all.agrees files args program own own slotted asks refers same).2⟩
/-- What `driver_system` says for this link and the functions of the witness: the file is right, and it is the one above. -/
theorem accepted : (driven DriverWitness.calls).link files args = some own ∧ Shows program own := by
  obtain ⟨correct,faith,threads,drives⟩ := DriverWitness.together
  refine ⟨?_,((driver_system correct faith threads drives).agrees files args program own own slotted asks refers refers).2⟩
  exact (drives_asked faith threads drives slotted asks).symm.trans refers
end SystemExample
