import IncrementalElf

/-! The last step of an in-place update. The digest is a parameter of the layout.
Read it from the repaired image with the stamp range cleared, even when the old
digest is still present. No property of the hash function is needed. -/
namespace IncrementalElf.Production
open PatchedLink (Stamp stamped)

def publish (zero : UInt8) (stamp : Option (Stamp UInt8)) (b : ByteArray) : ByteArray :=
  match stamp with
  | none => b
  | some s =>
    let cleared := fun i => if s.start ≤ i ∧ i < s.stop then some zero else bytes b i
    ⟨(List.ofFn fun i : Fin b.data.size =>
      if s.start ≤ i.val ∧ i.val < s.stop then s.digest cleared i.val else b.data[i.val]).toArray⟩

/-- The final store can replace just the stamp. Its range must fit the file. -/
theorem publish_exact (zero : UInt8) (stamp : Option (Stamp UInt8)) (b : ByteArray)
    (fits : ∀ s ∈ stamp, s.stop ≤ b.data.size) :
    bytes (publish zero stamp b) = stamped zero stamp (bytes b) := by
  cases stamp with
  | none => rfl
  | some s =>
    have top := fits s rfl
    funext i
    simp only [publish,bytes,List.toList_toArray,stamped]
    by_cases h : i < b.data.size
    · rw [List.getElem?_eq_getElem (by simpa using h),List.getElem_ofFn,
        Array.getElem?_toList,Array.getElem?_eq_getElem h]
      split <;> rfl
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h),
        ite_eq_right (by omega),List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)]

#print axioms publish_exact
end IncrementalElf.Production
