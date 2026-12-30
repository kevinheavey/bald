import IcfCounters

/-! A hash that comes twice is kept. -/
open Aeneas Aeneas.Std Result bald_icf_prefilter.duplicates
namespace IcfCountersExample

def empty : Counters := ⟨.from [0#u64] (by simp; scalar_tac),15#usize⟩
theorem holds : IcfCounters.Holds empty [] := by
  refine ⟨⟨by simp [empty],by simp [empty]; scalar_tac⟩,fun i => ?_⟩
  have none_ (p : Nat) : IcfCounters.bit empty.words.val p = false := by
    simp only [IcfCounters.bit,empty,alloc.vec.Vec.from_val]
    cases h : ([0#u64] : List Std.U64)[p / 64]? with
    | none => rfl
    | some w =>
      obtain rfl : w = 0#u64 := List.mem_singleton.mp (List.mem_of_getElem? h)
      simp
  simp [none_,IcfCounters.uses]

theorem twice : ∃ c d, Counters.insert empty 7#u64 = ok c ∧ Counters.insert c 7#u64 = ok d ∧ Counters.repeated d 7#u64 = ok true := by
  obtain ⟨c,one,_,held⟩ := IcfCounters.insert_holds empty [] holds 7#u64
  obtain ⟨d,two,_,held⟩ := IcfCounters.insert_holds c _ held 7#u64
  exact ⟨c,d,one,two,IcfCounters.keeps d _ held 7#u64 (by simp)⟩

#print axioms twice
end IcfCountersExample
