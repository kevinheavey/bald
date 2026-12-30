import RetpolineEntry
open Aeneas Aeneas.Std Result bald_x86_retpoline
/-! Entries of a retpoline PLT at 0x1020, with the header at 0x1000 and the word at 0x3018. -/
namespace RetpolineEntryExample

def room : Slice Std.U8 := .from (List.replicate 32 0#u8) (by simp; scalar_tac)

theorem bound_written : ∃ r, write_x86_64_entry room (Array.make 3#usize [0x1000#u64,0x1020#u64,0x3018#u64]) 0#u64 true = ok r ∧ r.val.length = 32 := by
  obtain ⟨r,run,a,b,is,la,lb,_⟩ := Straight.result (RetpolineEntry.bound room 0x1000#u64 0x1020#u64 0x3018#u64 0#u64 (by simp [room]) (by scalar_tac) (by constructor <;> decide) (by constructor <;> decide))
  exact ⟨r,run,by rw [is]; simp [room,la,lb]⟩

theorem lazy_written : ∃ r, write_x86_64_entry room (Array.make 3#usize [0x1000#u64,0x1020#u64,0x3018#u64]) 5#u64 false = ok r ∧ r.val.length = 32 := by
  obtain ⟨r,run,a,b,c,d,e,is,la,lb,lc,ld,le,_⟩ := Straight.result (RetpolineEntry.lazy room 0x1000#u64 0x1020#u64 0x3018#u64 5#u64 (by simp [room]) (by scalar_tac) (by scalar_tac)
    (by constructor <;> decide) (by decide) (by decide) (by constructor <;> decide))
  exact ⟨r,run,by rw [is]; simp [room,la,lb,lc,ld,le]⟩

#print axioms bound_written
#print axioms lazy_written
end RetpolineEntryExample
