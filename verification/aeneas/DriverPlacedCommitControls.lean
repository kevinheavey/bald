import DriverPlacedCommit
import DriverPlacedWordControls

/-! Reject a one-byte shift and an in-place change to the displacement.
The live control reaches a named disk with a single input writer and
empty remaining jobs. Header validity is asserted only under Ready. -/
open Aeneas Aeneas.Std LinkRoutes DriverProductionPublish
open DriverProductionOutcome DriverCommittedField DriverPlacedWord
namespace DriverPlacedCommit.Controls

theorem reject {b : ByteArray} {p : Nat} (field : Field p b) :
    let changed := store b (p+3,0)
    ¬Field (p+1) b ∧ changed.size = b.size ∧ ¬Field p changed := by
  have first {q z} (h : Field q z) : Relr.Elf.bytes z (q+3) = 1 :=
    (List.cons.inj h.2.1).1
  have second : Relr.Elf.bytes b (p+4) = 0 :=
    (List.cons.inj (List.cons.inj field.2.1).2).1
  let changed := store b (p+3,0)
  have size : changed.size = b.size := Array.size_setIfInBounds
  have room : p+3 < b.data.size := Nat.lt_of_lt_of_le (by omega : p+3 < p+8) field.1
  have byte : Relr.Elf.bytes changed (p+3) = 0 := by
    rw [Relr.Elf.bytes,dite_eq_left (show p+3 < changed.size by rw [size]; exact room)]
    change ((b.data.setIfInBounds (p+3) 0)[p+3]'(by simpa using room)).toNat = _
    rw [Array.getElem_setIfInBounds room,ite_eq_left rfl]
    rfl
  exact ⟨fun h => Nat.zero_ne_one (second.symm.trans (first h)),size,
    fun h => Nat.zero_ne_one (byte.symm.trans (first h))⟩

theorem shifted {a t w u c} (h : Seen a t w u c) :
    c.near (t.addr.val+3) 4 ≠ some (t.offset.val+4) := by
  rw [h.position]; simp

attribute [-instance] FieldsExample.instForeignCallsUnit_fieldsExample FieldsExample.instForeignUnit_fieldsExample
attribute [local instance] DriverPcPlaced.Controls.instForeignUnit_driverPcPlacedControls
  DriverPlacedWord.Controls.instForeignModel_driverPlacedWordControls
  DriverProductionApplyTables.Controls.instForeignModel
  DriverProductionApplyTables.Controls.instForeignCallsModel

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem live (strip : Bool) :
    ∃ (t : Host) (u : Slice Std.U8) (n : Nat), ∃ ticks log b out,
      DriverAppliedJobs.applyJobs (queue (content t u []) [] [] []) (zeros n) ticks =
        some (log,b) ∧
      run (fun _ => none) "tmp" (job strip).output (job strip).loading.missing.fatal
        1#u64 true (some b) = some out ∧
      out "out" = some b ∧ out "tmp" = none ∧
      run (fun _ => none) "tmp" "out" false 1#u64 false (some b) = none ∧
      288 ≤ t.offset.val ∧ Field t.offset.val b ∧ ¬Field (t.offset.val+1) b ∧
      ¬Field t.offset.val (store b (t.offset.val+3,0)) := by
  obtain ⟨s,a,t,site,S,v,u,ticks,log,b,frame,_,_,_,emitted,exec,_⟩ :=
    DriverPlacedWord.Controls.live
  have done : DriverAppliedJobs.applyJobs (queue (content t u []) [] [] []) (zeros a.finish)
      ticks = some (log,b) := by
    simpa only [content,List.append_nil,DriverPlacedWord.Controls.buffer,zeros] using exec
  have empty : Remaining a t [] := by simp [Remaining]
  obtain ⟨bounded,away⟩ := zones frame emitted empty
  have ranges : Ranges a a.finish [] [] := ⟨by simp,by simp⟩
  have head := frame.headers.2.trans (Nat.le_trans (Nat.le_add_right _ _) frame.location.text.file)
  obtain ⟨apart,bounds⟩ := ranges.permissions head le_rfl bounded
  have field := (backing emitted le_rfl away apart bounds done).2.2
  obtain ⟨bad,_,broken⟩ := reject field
  obtain ⟨out,ok,shown,gone,_⟩ := Publish.installed
    (fs := stage (fun _ => none) "tmp" b) (working := "tmp") (path := "out") (b := b)
    (by simp [stage]) (by simp [stage])
  refine ⟨t,u,_,ticks,log,b,out,done,?_,shown,gone,refused _ _ _ _ _ _ _ (.inr (.inr rfl)),
    frame.headers.1 ▸ frame.headers.2,field,bad,broken⟩
  rw [run_eq,deliver,Option.bind_some,release_eq]
  exact ok

#print axioms reject
#print axioms shifted
#print axioms live
end DriverPlacedCommit.Controls
