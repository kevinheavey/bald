import LimitRound

/-! Successful field and descriptor checks imply all byte inequalities.
The byte-page memory32 case uses both caps. -/
open Aeneas Aeneas.Std Result limits
namespace Wasm.Limits

theorem valid {x} (ok : reports x = []) : Fits x := by
  obtain ⟨field,enc⟩ := (silent x).mp ok
  obtain ⟨h,r,m⟩ := (clean x).mp field
  obtain ⟨i,q,g⟩ := (format_ok x).mp enc
  have pageEq := initial_exact h r
  rw [PageOK,pageEq,pageCap] at i
  have bound := Nat.mul_le_mul_right (span x) i
  refine ⟨by rw [← scale]; exact h.1,?_,?_,i,?_,(grows_iff h r).mp g⟩
  · rcases h.2 with z | le
    · exact Or.inl z
    · right
      rw [byteCap]
      exact le_min le ((covers h r).trans bound)
  · intro n e
    obtain ⟨a,lo,hi⟩ := r n e
    rw [cursor h] at lo
    rw [scale] at a
    rw [byteCap]
    rw [initialPages,e] at bound
    exact ⟨a,lo,le_min hi (by simpa only [mul _ _ a] using bound)⟩
  · intro n e
    obtain ⟨a,_,hi⟩ := m n e
    have pagesFit := q n e
    rw [scale,pageCap] at pagesFit
    rw [scale] at a
    rw [byteCap]
    have b := Nat.mul_le_mul_right (span x) pagesFit
    rw [mul _ _ a] at b
    exact ⟨a,le_min hi b⟩

theorem heap_valid {x} (f : Fits x) : HeapOK x := by
  refine ⟨by rw [scale]; exact f.aligned, f.space.imp_right fun le => ?_⟩
  rw [byteCap] at le
  exact (le_min_iff.mp le).1

theorem initial_valid {x} (f : Fits x) : InitialOK x := by
  intro n e
  obtain ⟨a,lo,hi⟩ := f.requested n e
  rw [byteCap] at hi
  rw [scale,cursor (heap_valid f)]
  exact ⟨a,lo,(le_min_iff.mp hi).1⟩

#print axioms valid
#print axioms heap_valid
#print axioms initial_valid
end Wasm.Limits
