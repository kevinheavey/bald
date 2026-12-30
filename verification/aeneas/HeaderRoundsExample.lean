import HeaderRounds

/-! The program headers of an ordinary program: four LOADs and five others. -/
open Aeneas Aeneas.Std Result bald_layout_script_phdr_members.reserve
namespace HeaderRoundsExample

def room : HeaderRoom := ⟨false,none,4#u64,5#u64,0#u64,0#u64,⟨none,0#u64⟩,⟨none,0#u64⟩⟩

/-- Its table has nine rows. -/
theorem example_table : room.table none = ok 9#u64 := by
  obtain ⟨t,run,is⟩ := HeaderRounds.table_exact room none (by decide) (by decide)
  rw [run,show t = 9#u64 from UScalar.eq_of_val_eq (is.trans (by decide))]

#print axioms example_table
end HeaderRoundsExample
