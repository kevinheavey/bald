import BucketStep
import BucketReach

/-! A head pointing straight at the second entry can never cover
both symbols. The first word must continue and the last must stop. -/
open Aeneas Aeneas.Std Result ControlFlow buckets
namespace Evidence.Bucket

noncomputable def validate (b : Std.U64) (a c : Std.U32) (x : Bool) (i : Std.Usize) :=
  scan b a c x false i >>= finish complete_gnu

theorem afterC (b : Std.U64) (a c : Std.U32) (x : Bool) :
    scan b a c x false 1#usize =
      if upper c ≠ upper 177672#u32 then ok (unfindable,seen x false)
      else if ¬ has b probeC then ok (excluded,seen x false)
      else if c.val % 2 = 0 then ok (invalidIndex,seen x true)
      else ok (.Ok (),seen x true) := by
  have stop := outside b a c x true 2#usize (by exact le_rfl)
  unfold scan GnuTable.visit_loop at stop ⊢
  rw [loop.eq_def]
  simp only [probesC]
  split_ifs <;> simp only [bind_ok,stop]

theorem afterA (b : Std.U64) (a c : Std.U32) :
    scan b a c false false 0#usize =
      if upper a ≠ upper 177670#u32 then ok (unfindable,seen false false)
      else if ¬ has b probeA then ok (excluded,seen false false)
      else if a.val % 2 = 0 then scan b a c true false 1#usize
      else ok (.Ok (),seen true false) := by
  unfold scan GnuTable.visit_loop
  rw [loop.eq_def]
  simp only [probesA]
  split_ifs <;> simp only [bind_ok]

theorem finalLink (b : Std.U64) (a c : Std.U32) (x : Bool) :
    checks (validate b a c x 1#usize) (x = true ∧ c = 177673#u32 ∧ has b probeC) := by
  rw [validate,afterC]
  by_cases good : upper c = upper 177672#u32
  · simp only [good,ne_eq,not_true_eq_false,ite_false]
    by_cases probe : has b probeC
    · simp only [probe,not_true_eq_false,ite_false]
      rcases (secondChain c).mp good with rfl | rfl
      · simp [checks,finish,invalidIndex]
      · cases x <;> simp [checks,finish,gnuComplete,gnuMiss]
    · simp [probe,checks,finish,excluded]
  · have bad : c ≠ 177673#u32 := fun h => good ((secondChain c).mpr (.inr h))
    simp [good,bad,checks,finish,unfindable]

theorem fullChain (b : Std.U64) (a c : Std.U32) :
    checks (validate b a c false 0#usize)
      (a = 177670#u32 ∧ c = 177673#u32 ∧ has b probes) := by
  rw [validate,afterA,bothProbes]
  by_cases good : upper a = upper 177670#u32
  · simp only [good,ne_eq,not_true_eq_false,ite_false]
    by_cases probe : has b probeA
    · simp only [probe,not_true_eq_false,ite_false]
      rcases (firstChain a).mp good with rfl | rfl
      · simpa [validate] using finalLink b 177670#u32 c true
      · simp [checks,finish,gnuComplete,gnuMiss]
    · simp [probe,checks,finish,excluded]
  · have bad : a ≠ 177670#u32 := fun h => good ((firstChain a).mpr (.inl h))
    simp [good,bad,checks,finish,unfindable]

#print axioms fullChain
end Evidence.Bucket
