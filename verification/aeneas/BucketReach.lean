import BucketFinish

/-! Classify every pair of links. The traversal cannot diverge even
on cycles, since following a link marks its source. -/
open Aeneas Aeneas.Std Result buckets
namespace Evidence.Bucket

def checks (run : Result Answer) (condition : Prop) : Prop :=
  run ⦃ r => r = .Ok () ↔ condition ⦄

theorem large (h : Std.U32) (b : 3#usize ≤ idx h) :
    h ≠ 0#u32 ∧ h ≠ 1#u32 ∧ h ≠ 2#u32 := by
  simp only [idx] at b
  have eq := index32 h
  scalar_tac

theorem forward (a b : Std.U32) :
    checks (test a b true false (idx a)) (a = 2#u32 ∧ b = 0#u32) := by
  rcases rows a with rfl|rfl|rfl|bad
  · simp [checks,test,cast0,stop,finish,sysvComplete,sysvMiss]
  · simp [checks,test,cast1,revisitA,finish,invalid]
  · rw [cast2,test,followB]
    change checks (test _ _ true true _) _
    rw [allSeen]
    by_cases z : b = 0#u32 <;> simp [checks,z,invalid]
  · have ne := (large a bad).2.2
    simp [checks,test,reject a b true false _ bad,ne,finish,invalid]

theorem reverse (a b : Std.U32) :
    checks (test a b false true (idx b)) (b = 1#u32 ∧ a = 0#u32) := by
  rcases rows b with rfl|rfl|rfl|bad
  · simp [checks,test,cast0,stop,finish,sysvComplete,sysvMiss]
  · rw [cast1,test,followA]
    change checks (test _ _ true true _) _
    rw [allSeen]
    by_cases z : a = 0#u32 <;> simp [checks,z,invalid]
  · simp [checks,test,cast2,revisitB,finish,invalid]
  · have ne := (large b bad).2.1
    simp [checks,test,reject a b false true _ bad,ne,finish,invalid]

def bothOrders (h a b : Std.U32) : Prop :=
  (h = 1#u32 ∧ a = 2#u32 ∧ b = 0#u32) ∨ (h = 2#u32 ∧ b = 1#u32 ∧ a = 0#u32)

theorem reach (h a b : Std.U32) :
    checks (test a b false false (idx h)) (bothOrders h a b) := by
  rcases rows h with rfl|rfl|rfl|bad
  · simp [checks,test,cast0,stop,finish,sysvComplete,sysvMiss,bothOrders]
  · rw [cast1,test,followA]
    simpa [test,bothOrders] using forward a b
  · rw [cast2,test,followB]
    simpa [test,bothOrders] using reverse a b
  · obtain ⟨_,one,two⟩ := large h bad
    simp [checks,test,reject a b false false _ bad,one,two,finish,invalid,bothOrders]

#print axioms reach

end Evidence.Bucket
