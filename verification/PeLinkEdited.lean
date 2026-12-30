import PeLinkMeaning
import CoreLinkFill

/-! Bytes of the file that no writer touches. Bald makes a file of zeros, with trap instructions in the code sections, and then each writer writes its own range.
So all other bytes are as they were (`Edited`). `zeros` is for gaps between sections and for storage that starts out as zeros. See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link

/-- `out` is `start` after writers that only touch these ranges of the file, `(place, bytes)` each. -/
structure Edited (start out : ByteArray) (edits : List (Nat × Nat)) : Prop where
  size : out.size = start.size
  others : ∀ i, (∀ e ∈ edits, i < e.1 ∨ e.1+e.2 ≤ i) → out.data[i]? = start.data[i]?

namespace Edited
variable {a b c : ByteArray} {es fs : List (Nat × Nat)}

theorem refl : Edited a a [] := ⟨rfl,fun _ _ => rfl⟩

/-- One writer after the other. -/
theorem trans (h : Edited a b es) (g : Edited b c fs) : Edited a c (es ++ fs) :=
  ⟨g.size.trans h.size,fun i free => (g.others i fun e mem => free e (List.mem_append_right _ mem)).trans (h.others i fun e mem => free e (List.mem_append_left _ mem))⟩

/-- What is only in larger ranges is in the smaller ones. -/
theorem wider (h : Edited a b es) (inside : ∀ e ∈ es, e.2 = 0 ∨ ∃ f ∈ fs, f.1 ≤ e.1 ∧ e.1+e.2 ≤ f.1+f.2) : Edited a b fs := by
  refine ⟨h.size,fun i free => h.others i fun e mem => ?_⟩
  rcases inside e mem with none_ | ⟨f,there,lo,hi⟩
  · omega
  · have := free f there; omega

theorem put {p n v : Nat} (h : CoreLink.Patch.Put a b p n v) : Edited a b [(p,n)] := ⟨h.size,fun i free => h.others i (free _ (.head _))⟩

/-- All fields of a section. -/
theorem filled {ι : Type} {place : ι → Option (Nat × Nat)} {gives : ι → Nat → Nat → Prop} {qs : List ι} (h : CoreLink.Patch.Filled place gives qs a b) :
    Edited a b (qs.filterMap place) := ⟨h.size,fun _ free => h.others free⟩

/-- **Zeros stay where nobody writes.** -/
theorem zeros (h : Edited a b es) {p q : Nat} (blank : ∀ i, p ≤ i → i < q → i < a.size → a.data[i]? = some 0)
    (free : ∀ e ∈ es, e.2 = 0 ∨ e.1+e.2 ≤ p ∨ q ≤ e.1) : Zeros b p q := by
  unfold Zeros
  rw [ByteArray.data_extract,Array.all_eq_true]
  intro i lt
  have size : b.data.size = b.size := rfl
  have inside : p+i < q ∧ p+i < b.size := by simp only [Array.size_extract] at lt; omega
  have zero := (h.others (p+i) fun e mem => by rcases free e mem with h | h | h <;> omega).trans (blank _ (by omega) inside.1 (h.size ▸ inside.2))
  rw [Array.getElem?_eq_getElem (show p+i < b.data.size from inside.2)] at zero
  rw [Array.getElem_extract,Option.some.inj zero]
  rfl

end Edited

/-- **A gap in a section of the file holds zeros** if nobody writes there. -/
theorem shows_zeros {x : Output} {start : ByteArray} {edits : List (Nat × Nat)} (edited : Edited start x.bytes edits) {at_ n : Nat} {r : Region}
    (region : x.mapped.region at_ n = some r)
    (blank : ∀ i, r.offset ≤ i → i < r.offset+r.stored → i < start.size → start.data[i]? = some 0)
    (free : ∀ e ∈ edits, e.2 = 0 ∨ e.1+e.2 ≤ r.offset+(at_-r.address) ∨ r.offset+(at_-r.address+n) ≤ e.1) : ∃ r d, x.Shows at_ n d r ∧ d.size = 0 := by
  refine ⟨r,.empty,⟨region,Nat.zero_le _,.inl rfl,?_,?_⟩,rfl⟩
  · simp [ByteArray.size_empty]
  · refine edited.zeros (fun i lo hi lt => blank i ?_ ?_ lt) fun e mem => ?_
    · simp only [ByteArray.size_empty] at lo; omega
    · omega
    · simp only [ByteArray.size_empty]
      rcases free e mem with h | h | h
      · exact .inl h
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (by omega))

#print axioms Edited.zeros
#print axioms shows_zeros
end PeLink.Meaning
