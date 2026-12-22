import LinkWorkerFiles

/-! Keep the packed table and the checked shard runs with the
operations that read and replace the temporary file words. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

def runSlots (d : NameData) (n : Std.Usize) (r : Request) (j : Job)
    (t : Keys.Table) (schedule : List SlotWrite) : Result Defining.Vectors := do
  let m ← Worker.run (writeSlot r t) schedule (carries d n r)
  readSlots m j

structure SlotPlan (d : NameData) (n : Std.Usize) (r : Request) (j : Job)
    (flags : InputRow → Std.U32) (ss : List Keys.Shard) (total : Std.U32)
    (ps : List NamePart) (t : Keys.Table) : Prop where
  source : ∃ packed bs, Directory ss d n r j total bs t ∧ NameParts d n r j flags packed ss bs t ps
  unique : ((slotWrites ps).map SlotWrite.slot).Nodup
  coverage : ((slotWrites ps).map SlotWrite.slot).Perm ((activeRows r j).map address)
  writes : ∀ schedule, schedule.Perm (slotWrites ps) →
    Worker.run (writeSlot r t) schedule (carries d n r) = ok (finished d n ss r j)

variable {d : NameData} {n : Std.Usize} {ns : Keys.Widths} {r : Request} {j : Job}
    {ss : List Keys.Shard} {flags : InputRow → Std.U32} {total : Std.U32} {ps : List NamePart}
    {choose : SelectorFn} {l : Layout} {out : ByteArray} {t : Keys.Table}

theorem TargetTables.slots (targets : TargetTables d n ns flags choose r j l out total ps)
    (ready : prepare r = .ok j) :
    ∃ t, SlotPlan d n r j flags ((workers d n ns r j).map Keys.Work.shard) total ps t := by
  obtain ⟨fs,counts,bs,t,_,_,_,pub,parts,_⟩ := targets
  exact ⟨t,⟨fs,bs,pub.directory,parts⟩,parts.work.nodup_iff.mpr (slot_once ready),parts.work,
    fun _ order => parts.publish pub.directory ready order⟩

theorem SlotPlan.vectors (plan : SlotPlan d n r j flags ss total ps t)
    {ids : Defining.Vectors} (indexed : Defining.Indexed ss (d.route n) r j ids)
    (schedule : List SlotWrite) (order : schedule.Perm (slotWrites ps)) :
    runSlots d n r j t schedule = ok ids := by
  rw [runSlots,plan.writes _ order,bind_ok,read_finished,indexed.run]

end LinkReference.Batch
