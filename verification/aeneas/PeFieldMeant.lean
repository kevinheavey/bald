import PeRelocWhole
import PeFieldPut
import PeLinkFields
import PeLinkRebase

/-! From the writers of a relocated field to the claim: if the writer got the address or number that the relocation means, then the field holds
what the claim asks for (`Computed`), and the list of base relocations gets the field exactly if the loader has to correct it. -/
open Aeneas Aeneas.Std Result bald_pe_reloc_field
open PeLink PeLink.Meaning PeLink.Reloc PeField PeRelocApply PeRelocWhole
open LinkBytes (bytes)
namespace PeFieldMeant

/-- The writer's input `i` is for the relocation `q` of a part at `at_`, computed for `m`. -/
structure For (l : Link) (out : Output) (im : Image) (f at_ : Nat) (q : Fixup) (m : Meant) (i : RelocInput) : Prop where
  base : i.image_base.val = out.view.base
  site : i.site_rva.val = at_+q.offset
  field : i.field.val = q.offset
  kind : i.rtype.val = q.kind
  machine : machine i = l.options.machine
  /-- An object for Windows stores the addend in the field. -/
  addend : q.addend = 0
  goal : i.target_rva.val = match m with | .address v | .corrected v => v | .number n => n
  fixed : i.target_absolute = (m matches .number _)
  /-- No absolute symbol is that large. -/
  small : i.target_rva.val < 2^63
  /-- The output section of the target, where it counts. -/
  home : ∀ rule, l.rule? q = .ok (some rule) → sectional rule = true → ∀ u c, l.target out im f q = .ok (u,c) →
    (PeRelocApply.target i).origin = u.origin ∧ (PeRelocApply.target i).number = u.number

theorem For.is {l out im f at_ q m i} (h : For l out im f at_ q m i) : m.Is out.view.base (PeRelocApply.target i) where
  rva := by
    have goal := h.goal
    have fixed := h.fixed
    have base := h.base
    have small := h.small
    have whole : extend 64 i.target_rva.val = i.target_rva.val := by unfold extend; rw [ite_eq_left (by omega)]
    cases m <;> simp_all [PeRelocApply.target]
  fixed := by
    have fixed := h.fixed
    cases m <;> simpa [PeRelocApply.target] using fixed

/-- What the writer leaves is what the claim asks for. `rule` is the relocation's own, or for a call that never runs the one that cuts. -/
theorem computed {l : Link} {out : Output} {im : Image} {f at_ : Nat} {q : Fixup} {m : Meant} {i : RelocInput} (h : For l out im f at_ q m i)
    {own used : Reloc.Rule} (known : l.rule? q = .ok (some own))
    (which : used = own ∨ (l.absent f q.target = true ∧ m = .number 0 ∧ used = ⟨.relative 4,.bytes 4 .wrap⟩ ∧ own.field.width = 4 ∧
      ∀ old, Field.calls? out at_ ⟨q.offset,own,PeRelocApply.target i,q.addend,old,none,true⟩ = some 4))
    {file after : Slice Std.U8} {moves moved : alloc.vec.Vec (Std.U64 × Std.U16)} (fills : Fills (.rule used) i file after moves moved) :
    ∃ v, CoreLink.Patch.Put (bytes file.val) (bytes after.val) q.offset own.field.width v ∧
      Computed l out im f at_ q m (Relr.Elf.number (bytes file.val) q.offset own.field.width) v := by
  obtain ⟨room,⟨v,run,put⟩,_⟩ := fills
  have width : used.field.width = own.field.width := by
    rcases which with rfl | ⟨_,_,rfl,w,_⟩
    · rfl
    · exact w.symm
  rw [width,h.field] at room put run
  have old := PeFieldPut.number_word file.val q.offset own.field.width room
  have here : place i = ⟨out.view.base,at_+q.offset⟩ := by simp [place,h.base,h.site]
  rw [here,← old] at run
  refine ⟨v,PeFieldPut.put_stored room put,⟨own,PeRelocApply.target i,known,h.is,h.home own known,?_⟩⟩
  rw [h.addend]
  rcases which with rfl | ⟨absent,zero,rfl,_,calls⟩
  · exact .inl run
  · exact .inr (.inr ⟨absent,zero,by have := calls (Relr.Elf.number (bytes file.val) q.offset own.field.width); rw [h.addend] at this; exact this,run⟩)

/-- The base relocation goes into the list exactly if the claim asks for one. -/
theorem moves {l : Link} {out : Output} {im : Image} {f at_ : Nat} {q : Fixup} {m : Meant} {i : RelocInput} (h : For l out im f at_ q m i)
    {own : Reloc.Rule} {file after : Slice Std.U8} {moves moved : alloc.vec.Vec (Std.U64 × Std.U16)} (fills : Fills (.rule own) i file after moves moved) :
    moved.val = moves.val ++ match m.rebase own with | .ok (some k) => [(i.site_rva,⟨BitVec.ofNat 16 k⟩)] | _ => [] := by
  have same : own.rebase (PeRelocApply.target i) = m.rebase own := by
    have fixed := h.fixed
    cases m <;> simp only at fixed <;> simp [Meant.rebase,Rule.rebase,PeRelocApply.target,fixed]
  rw [fills.2.2,movement,same]
  rcases m.rebase own with _ | (_ | _) <;> rfl

#print axioms computed
#print axioms moves
end PeFieldMeant
