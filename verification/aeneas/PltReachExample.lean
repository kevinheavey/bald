import PltReach
import PltReachCases

/-! A PLT with IBT for one function, whose words follow the code. -/
open Aeneas Aeneas.Std Result bald_output_dyn_tables PltReachCases
namespace PltReachExample

def code := part 0x1020#u64 0x10#u64
def lazy := part 0x1000#u64 0x20#u64
def words := part 0x2000#u64 0x20#u64

/-- What the writer gets for these sections. -/
def places : bald_x86_retpoline.plt.Plt := ⟨⟨0x1000#u64,0x1000#usize⟩,some ⟨0x1020#u64,0x1020#usize⟩,⟨0x2000#u64,0x2000#usize⟩,⟨0x500#u64,0x500#usize⟩,0x1800#u64,false⟩

/-- **Bald accepts it, and both parts of the code reach the word.** -/
theorem checked : plt.check_x86_64_reach code (some lazy) words = ok (.Ok ()) ∧ PltWriter.Reaches places 1 places.code (16+1*16) ∧ PltWriter.Reaches places 1 ⟨0x1020#u64,0x1020#usize⟩ (1*16) := by
  have run : plt.check_x86_64_reach code (some lazy) words = ok (.Ok ()) := PltReach.check_passes (by constructor <;> decide) (by rintro _ ⟨⟩; constructor <;> decide)
  obtain ⟨one,two⟩ := PltReach.check_fits run
  exact ⟨run,PltReach.reaches (two _ rfl) rfl rfl (by decide) (by decide),PltReach.reaches one rfl rfl (by decide) (by decide)⟩

#print axioms checked
end PltReachExample
