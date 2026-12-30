import IcfClasses

/-! Items 0 and 2 are equal, and all three are in one bucket. -/
open Aeneas Aeneas.Std Result bald_icf_partition
namespace IcfClassesExample

theorem sorted : ∃ ids s, IcfClasses.visit (fun n => n % 2) (fun _ => ()) [0#usize,1#usize,2#usize] ⟨fun _ => core.num.U32.MAX,.from [0#u32,0#u32,0#u32] (by simp; scalar_tac),0#usize⟩ = ok (ids,s) ∧
    ids.map UScalar.val = [0,1,0] ∧ s.count.val = 2 := by
  obtain ⟨⟨ids,s⟩,run,are,count⟩ := Straight.result (IcfClasses.partitioned (fun n => n % 2) (fun _ => ()) [0#usize,1#usize,2#usize]
    (.from [0#u32,0#u32,0#u32] (by simp; scalar_tac)) rfl (by simp) (by simp; scalar_tac))
  have firsts : IcfClasses.first (fun n => n % 2) 0 = 0 ∧ IcfClasses.first (fun n => n % 2) 1 = 1 ∧ IcfClasses.first (fun n => n % 2) 2 = 0 := by
    have low := IcfClasses.first_least (fun n => n % 2)
    have same := IcfClasses.first_key (fun n => n % 2) 1
    have a := low 0 0 rfl
    have b := low 1 1 rfl
    have c := low 2 0 rfl
    omega
  refine ⟨ids,s,run,are.trans ?_,count.trans ?_⟩ <;> simp [List.range_succ,firsts]

#print axioms sorted
end IcfClassesExample
