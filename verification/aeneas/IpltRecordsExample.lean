import IpltRecords
import ThreadFile
open Aeneas Aeneas.Std Result bald_iplt_table
open SystemLink SystemLink.Meaning
/-! The library of `ThreadFile` has the relocation that Bald makes for the first slot of its IFUNC table, so its stub calls `g`. -/
namespace IpltRecordsExample
open ThreadFile

def table : Igot := ⟨0x12d8#u64,8#u64⟩

theorem runs_g : ∃ f r, File.open bytes none = .ok f ∧ table.record 0#usize 37#u32 534#u64 = ok r ∧ (case f).calls 512 3 false = true := by
  obtain ⟨f,opened,own,all⟩ := opens
  have r := reads own all
  obtain ⟨x,a,run,slot,at_,info,addend⟩ := IpltRecords.record_exact table 0#usize 37#u32 534#u64 (by decide)
  obtain ⟨a',slot',is⟩ := IpltRecords.slot_exact table 0#usize (by decide)
  obtain rfl : a = a' := by simpa using slot.symm.trans slot'
  have is : a.val = 0x12d8 := is
  obtain ⟨i1,i2,i3⟩ := indirect (f := f)
  refine ⟨f,x,opened,run,IpltRecords.runs run slot (by decide) r.machine (by rw [is]; exact jumps own r) ?_ i1 i2 i3 (by rw [is]; exact foreign)⟩
  rw [at_,info,addend,is]
  exact listed r (e := ⟨0x12d8,37,0,534⟩) (by decide)

#print axioms runs_g
end IpltRecordsExample
