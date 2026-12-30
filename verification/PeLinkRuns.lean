import PeLinkOlder

/-! The pieces of an import table by the order in which a linker places them. A DLL has an empty piece at the front, one for each import, and zeros at the
end. If each is right behind the one before it, the entry and the slot of an import have the same index. See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link Relr

/-- A section that a linker places: its size, its alignment and its address. -/
structure Laid.Item where
  size : Nat
  align : Nat
  address : Nat
  deriving DecidableEq, Repr

/-- Each is right behind the one before it. -/
def Behind : Nat → List Laid.Item → Prop
  | _, [] => True
  | a, i :: rest => i.address = up i.align a ∧ Behind (i.address+i.size) rest

private theorem up_whole {a n : Nat} (h : n ∣ a) (pos : 0 < n) : up n a = a := by
  obtain ⟨k,rfl⟩ := h
  unfold up
  rw [show n*k+n-1 = n*k+(n-1) by omega,Nat.mul_add_div pos,Nat.div_eq_of_lt (by omega),Nat.add_zero,Nat.mul_comm]

/-- **Entries of one word have no gaps**, if they start at a multiple of it. -/
theorem Behind.entries {w : Nat} : ∀ {items : List Laid.Item} {a : Nat}, Behind a items → w ∣ a → (∀ i ∈ items, i.size = w ∧ 0 < i.align ∧ i.align ∣ w) →
    ∀ (k : Nat) i, items[k]? = some i → i.address = a+w*k
  | [], _, _, _, _, k, i, h => by simp at h
  | j :: rest, a, ⟨here,later⟩, whole, each, k, i, h => by
    obtain ⟨size,pos,divides⟩ := each j List.mem_cons_self
    have first : j.address = a := here.trans (up_whole (Nat.dvd_trans divides whole) pos)
    cases k with
    | zero => cases h; rw [first]; simp
    | succ k =>
      have := Behind.entries later (w := w) (by rw [first,size]; exact Nat.dvd_add whole (Nat.dvd_refl w)) (fun i mem => each i (List.mem_cons_of_mem _ mem)) k i (by simpa using h)
      rw [this,first,size,Nat.mul_succ]
      omega

/-- **The pieces of a DLL in one table**: an empty one, the `entries`, and `last`. The empty one is where the row of the DLL leads. -/
theorem Behind.pieces {w a : Nat} {front last : Laid.Item} {entries : List Laid.Item} (h : Behind a (front :: entries ++ [last])) (empty : front.size = 0) (whole : w ∣ front.address)
    (each : ∀ i ∈ entries ++ [last], i.size = w ∧ 0 < i.align ∧ i.align ∣ w) :
    (∀ (k : Nat) i, entries[k]? = some i → i.address = front.address+w*k) ∧ last.address = front.address+w*entries.length := by
  obtain ⟨_,rest⟩ := h
  rw [empty,Nat.add_zero] at rest
  have all := Behind.entries rest whole each
  refine ⟨fun k i at_ => all k i ?_,all entries.length last ?_⟩
  · change (entries ++ [last])[k]? = some i
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_
  · simp

#print axioms Behind.pieces
end PeLink.Meaning
