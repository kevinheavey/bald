import PeLinkPlaced
import PeLinkRowed

/-! What the linker adds is apart from the sections of the inputs, given Bald's layout. See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link

/-- Memory of this key is of no section that the claim gives an address: it is a table or code of the linker, or a slot that an import library of the older kind has as a
section. -/
def Key.Lone (x : Selected) (l : Link) : Key → Prop
  | .own _ => True
  | .part o n => ∀ f, x.object f = some o → (l.slotOf f n).isSome = true
  | _ => False

/-- The `n` bytes at `a` are inside what such a key has. -/
def Laid.Holds (y : Laid) (need : Key → Need) (x : Selected) (l : Link) (a n : Nat) : Prop :=
  0 < n ∧ ∃ k v, k.Lone x l ∧ (need k).shared = false ∧ y.address k = some v ∧ v ≤ a ∧ a+n ≤ v+(need k).size

/-- **No section of an input has any of these bytes.** -/
theorem Laid.away {y : Laid} {x : Selected} {l : Link} {need : Key → Need} (hx : x.Fits l) (hk : Kinds x l) (sound : y.Sound need) (needs : Needs x l y need)
    {a n : Nat} (h : y.Holds need x l a n) : l.Away (y.image x l) a n := by
  obtain ⟨some_,k,v,lone,alone,at_,low,high⟩ := h
  intro s mem
  obtain ⟨⟨t,w⟩,mem,hs⟩ := List.mem_filterMap.mp mem
  have stands := (image_at hx hk).mp (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem : (y.image x l).at t = some w)
  unfold Link.span? at hs
  split at hs
  · rename_i f m b e
    cases e
    split at hs
    · cases hs
    rename_i no
    obtain ⟨sec,hsec,hs⟩ := Option.bind_eq_some_iff.mp hs
    split at hs
    · cases hs
    rename_i full
    cases hs
    obtain ⟨k',is,at'⟩ := (key_of needs stands).resolve_right fun ⟨t,ht,h⟩ => no (by simp [ht,(image_at hx hk).mpr h])
    have size := (needs.meets k' f m sec is (by simp [at']) hsec).1
    -- A slot is no such section.
    have ne : k ≠ k' := by
      rintro rfl
      cases is with
      | @part _ o _ _ hf =>
        have slot := lone f hf
        generalize e : Thing.part f m = t at stands
        cases stands with
        | part | common =>
          obtain ⟨ef,en,none_⟩ := Link.thing_part e.symm
          rw [← ef,← en,none_] at slot; cases slot
        | cell hc => cases e; rw [hk.cells _ _ hc] at hf; cases hf
        | own => cases e; rw [hx.own] at hf; cases hf
        | slot | jump | made => cases e
      | common | cell | ends => exact lone
    rcases sound.separate ne at_ at' (by omega) (by omega) with h | h | h
    · exact .inr (by dsimp only; omega)
    · exact .inl (by dsimp only; omega)
    · rw [alone] at h; cases h.1
  · cases hs

/-- **What the linker adds has memory of its own,** if Bald has a place for each of these: slots, corrected fields, pointers that move, functions and handlers. -/
theorem Laid.clear {y : Laid} {x : Selected} {l : Link} {need : Key → Need} (hx : x.Fits l) (hk : Kinds x l) (sound : y.Sound need) (needs : Needs x l y need)
    {out : Output} {own : List (Nat × Nat × Nat)}
    (slots : ∀ m ∈ out.view.imports.toList, ∀ s ∈ m.slots.toList, y.Holds need x l s.1 out.view.machine.width)
    (moved : ∀ r ∈ out.view.relocations.toList, (l.moving out (y.image x l)).contains r.1 = false → out.imports.contains r.1 = false →
      y.Holds need x l r.1 out.view.machine.width)
    (corrected : ∀ c ∈ y.corrections, (l.corrected (y.image x l)).contains c.2.1 = false → y.Holds need x l c.2.1 (c.2.2/8))
    (functions : ∀ u ∈ out.view.unwind.toList, rowKey out.view.machine u ∈ own → y.Holds need x l u.start (u.stop-u.start))
    (handlers : ∀ a ∈ out.handlers, a ∉ l.handlers (y.image x l) → y.Holds need x l a 1) : Clear l out (y.image x l) own where
  slots m hm s hs := y.away hx hk sound needs (slots m hm s hs)
  moved r hr no no' := y.away hx hk sound needs (moved r hr no no')
  corrected c hc no := y.away hx hk sound needs (corrected c hc no)
  functions u hu ho := y.away hx hk sound needs (functions u hu ho)
  handlers a ha no := y.away hx hk sound needs (handlers a ha no)

#print axioms Laid.clear
end PeLink.Meaning
