import LinkReferenceDynamicExceptionObjects
import LinkReferenceDynamicExceptionProofs

/-! Section identity is file-relative. Weak hidden references, in
contrast, are shared by signature across all the linked objects. -/
namespace LinkReference.Dynamic.Exceptions

variable {slots : List Slot} {s t : Slot}

theorem fileId {i j : Nat} (lo : s.id < 65536) (hi : t.id < 65536) :
    (s.inFile i).id = (t.inFile j).id ↔ i = j ∧ s.id = t.id := by
  simp only [Slot.inFile]
  omega

theorem firstSlot (mem : s ∈ slots) :
    (winner slots s).reference = s.reference ∧
    ∃ pre post, slots = pre ++ winner slots s :: post ∧
      ∀ r ∈ pre, r.reference ≠ s.reference := by
  unfold winner
  cases h : slots.find? (fun r => r.reference == s.reference) with
  | none =>
    have miss := List.find?_eq_none.mp h s mem
    simp at miss
  | some w =>
    simpa using List.find?_eq_some_iff_append.mp h

theorem sameSlot (other : t ∈ slots) (eq : s.reference = t.reference) :
    winner slots s = winner slots t := by
  unfold winner
  rw [eq]
  cases h : slots.find? (fun r => r.reference == t.reference) with
  | none => have miss := List.find?_eq_none.mp h t other; simp at miss
  | some => rfl

/-- LLVM section-relative pointers never enter the competition
between named GNU references, including other words in the same file. -/
theorem localSlot (localRef : s.reference = []) (named : ∀ t ∈ slots, t.reference ≠ []) :
    winner slots s = s := by
  have miss : slots.find? (fun t => t.reference == s.reference) = none := by
    apply List.find?_eq_none.mpr
    intro t mem
    simp [localRef,named t mem]
  simp [winner,miss]

/-- Every original reference has exactly one surviving pointer
identity, independent of the number of copies in other objects. -/
theorem retained (mem : s ∈ slots) :
    t ∈ chosen slots ∧ t.reference = s.reference ↔ t = winner slots s := by
  constructor
  · rintro ⟨hit,name⟩
    obtain ⟨live,kept⟩ := List.mem_filter.mp hit
    exact (beq_iff_eq.mp kept).symm.trans (sameSlot mem name)
  · rintro rfl
    obtain ⟨name,pre,post,hs,_⟩ := firstSlot mem
    have live : winner slots s ∈ slots := by
      exact List.mem_iff_append.mpr ⟨pre,post,hs⟩
    exact ⟨List.mem_filter.mpr ⟨live,beq_iff_eq.mpr (sameSlot mem name)⟩,name⟩

/-- A handler's original index is unchanged. Following its reference
and dropping duplicate groups identify the very same selected slot. -/
theorem handlerSlot {r : Record} {i : Nat} {h : Handler} (row : r.types[i]? = some h)
    (live : h.slot ∈ slots) (consistent : slots.all fun s => (winner slots s).target == s.target) :
    ∃ d, (bindTypes slots r).types[i]? = some d ∧ d.index = h.index ∧
      d.slot.target = h.slot.target ∧ ∀ q, q ∈ chosen slots ∧
        q.reference = h.slot.reference ↔ q = d.slot := by
  refine ⟨⟨h.index,winner slots h.slot⟩,?_,rfl,?_,fun _ => retained live⟩
  · simp [bindTypes,row]
  · exact beq_iff_eq.mp (List.all_eq_true.mp consistent _ live)

end LinkReference.Dynamic.Exceptions
