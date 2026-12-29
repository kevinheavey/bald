import PeLinkImageRuntime

/-! What the loader reads of a table is what the file stores for it. The tables of a linker are proved as bytes of the file, and Windows
reads them by address. -/
namespace PeLink
open CoreLink Relr

private theorem pairwise_or {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {x y : α} (hx : x ∈ l) (hy : y ∈ l) :
    x = y ∨ R x y ∨ R y x := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hy
  rw [List.pairwise_iff_getElem] at h
  rcases Nat.lt_trichotomy i j with lt | rfl | gt
  · exact .inr (.inl (h i j hi hj lt))
  · exact .inl rfl
  · exact .inr (.inr (h j i hj hi gt))

/-- Only one section holds an address. -/
theorem region_only {b : ByteArray} {v : View} (h : Sound b v) {r : Region} (mem : r ∈ v.regions.toList) {a n : Nat} (pos : 0 < n)
    (low : r.address ≤ a) (high : a+n ≤ r.address+r.size) : (v.mapped b).region a n = some r := by
  cases c : (v.mapped b).region a n with
  | none =>
    have := List.find?_eq_none.mp c r mem
    simp only [decide_eq_true_eq] at this
    omega
  | some s =>
    have hs : s ∈ v.regions.toList := List.mem_of_find?_eq_some c
    have inside := List.find?_some c
    simp only [decide_eq_true_eq] at inside
    rcases pairwise_or (sections_apart h).1 mem hs with rfl | lt | lt
    · rfl
    · omega
    · omega

/-- A number that a section of the file stores. -/
theorem stored_number {b : ByteArray} {v : View} (h : Sound b v) {r : Region} (mem : r ∈ v.regions.toList) {a n : Nat} (pos : 0 < n)
    (low : r.address ≤ a) (high : a+n ≤ r.address+min r.size r.stored) :
    (v.memory b).number a n = .ok (Elf.number b (r.offset+(a-r.address)) n) := by
  have found := region_only h mem pos low (by omega)
  rw [Memory.number_ok,number_agrees h (by unfold Mapped.Covers; rw [found]; rfl)]
  congr 1
  unfold Mapped.number Elf.number
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.mp hi
  simp only [Mapped.byte,region_only h mem Nat.one_pos (a := a+i) (by omega) (by omega),Option.bind_some,Region.position]
  rw [ite_eq_left (by omega)]
  show Elf.bytes b _ = Elf.bytes b _
  congr 1; omega

/-- A table that a section stores can be read. -/
theorem stored_mapped {b : ByteArray} {v : View} (h : Sound b v) {r : Region} (mem : r ∈ v.regions.toList) (readable : r.read = true) {a n : Nat}
    (pos : 0 < n) (low : r.address ≤ a) (high : a+n ≤ r.address+r.size) : (v.memory b).mapped a n = true := by
  have found := region_only h mem pos low high
  unfold Memory.mapped
  rw [region_agrees h pos (by unfold Mapped.Covers; rw [found]; rfl),found]
  simpa using readable

end PeLink
