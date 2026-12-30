import PeLinkApart

/-! Where the memory is that a linker adds, for `Laid.clear`: in one of its tables, or in the slot that a member of an older import library has as a section.
See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link

/-- These bytes of the image are inside a table or code of the linker, which has a place of its own in Bald's layout. -/
def Laid.Table (y : Laid) (need : Key → Need) (from_ size : Nat) : Prop :=
  ∃ n v, (need (.own n)).shared = false ∧ y.address (.own n) = some v ∧ v ≤ from_ ∧ from_+size ≤ v+(need (.own n)).size

/-- Section `n` of file `f` is the slot of an import, as a member of an older library has it, and Bald placed it at `a`. -/
structure Laid.Member (y : Laid) (x : Selected) (l : Link) (w f n a : Nat) : Prop where
  slot : (l.slotOf f n).isSome = true
  /-- It is among the sections that Bald read, and no pointer that it leaves out. -/
  read : ∃ o b, x.object f = some o ∧ x.file o = some b ∧ n < b.sections.size ∧ (y.address (.part o n)).isSome = true
  size : ∃ s, l.section? f n = some s ∧ s.size = w ∧ s.flags &&& 0x80000000 ≠ 0
  at_ : (y.image x l).at (.slot f n) = some a

variable {y : Laid} {x : Selected} {l : Link} {need : Key → Need}

theorem Laid.Table.holds {from_ size a n : Nat} (h : y.Table need from_ size) (some_ : 0 < n) (low : from_ ≤ a) (high : a+n ≤ from_+size) : y.Holds need x l a n := by
  obtain ⟨k,v,alone,at_,lo,hi⟩ := h
  exact ⟨some_,.own k,v,trivial,alone,at_,by omega,by omega⟩

theorem Laid.Member.holds (hx : x.Fits l) (hk : Kinds x l) (needs : Needs x l y need) {w f n a : Nat} (some_ : 0 < w) (h : y.Member x l w f n a) :
    y.Holds need x l a w := by
  obtain ⟨o,b,hf,hb,lt,placed⟩ := h.read
  obtain ⟨s,hs,size,flags⟩ := h.size
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp placed
  have stands := (Laid.image_at hx hk).mp h.at_
  rw [show Thing.slot f n = l.thing f n by simp [Link.thing,h.slot]] at stands
  have at_ := (Stands.part_iff hx hk hf hb lt).mp stands
  simp only [Laid.assigned,hv,Option.some_or,Option.some.injEq] at at_
  subst at_
  have meets := needs.meets _ f n s (.part hf hb lt) placed hs
  refine ⟨some_,.part o n,v,fun g hg => ?_,?_,hv,Nat.le_refl _,by omega⟩
  · rw [hx.apart g f o hg hf]; exact h.slot
  · cases e : (need (.part o n)).shared with
    | false => rfl
    | true => exact absurd (meets.2.2 e).1 flags

/-- **What the linker adds has memory of its own.** Slots are in its tables or in members of older libraries, and its functions are in its code. -/
theorem Laid.clear_added (hx : x.Fits l) (hk : Kinds x l) (sound : y.Sound need) (needs : Needs x l y need) {out : Output} {own : List (Nat × Nat × Nat)}
    (slots : ∀ m ∈ out.view.imports.toList, (∃ from_ size, y.Table need from_ size ∧ ∀ s ∈ m.slots, from_ ≤ s.1 ∧ s.1+out.view.machine.width ≤ from_+size) ∨
      ∀ s ∈ m.slots, ∃ f n, y.Member x l out.view.machine.width f n s.1)
    (functions : ∀ u ∈ out.view.unwind.toList, rowKey out.view.machine u ∈ own → ∃ from_ size, y.Table need from_ size ∧ from_ ≤ u.start ∧ u.start < u.stop ∧ u.stop ≤ from_+size)
    (moved : ∀ r ∈ out.view.relocations.toList, (l.moving out (y.image x l)).contains r.1 = false → out.imports.contains r.1 = false →
      y.Holds need x l r.1 out.view.machine.width)
    (corrected : ∀ c ∈ y.corrections, (l.corrected (y.image x l)).contains c.2.1 = false → y.Holds need x l c.2.1 (c.2.2/8))
    (handlers : ∀ a ∈ out.handlers, a ∉ l.handlers (y.image x l) → y.Holds need x l a 1) : Clear l out (y.image x l) own := by
  have wide : 0 < out.view.machine.width := by cases out.view.machine <;> decide
  refine Laid.clear hx hk sound needs (fun m hm s hs => ?_) moved corrected (fun u hu ho => ?_) handlers
  · rcases slots m hm with ⟨from_,size,table,all⟩ | all
    · obtain ⟨low,high⟩ := all s (Array.mem_toList_iff.mp hs)
      exact table.holds wide low high
    · obtain ⟨f,n,member⟩ := all s (Array.mem_toList_iff.mp hs)
      exact member.holds hx hk needs wide
  · obtain ⟨from_,size,table,low,full,high⟩ := functions u hu ho
    exact table.holds (by omega) low (by omega)

#print axioms Laid.clear_added
end PeLink.Meaning
