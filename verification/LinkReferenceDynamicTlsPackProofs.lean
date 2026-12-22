import LinkReferenceDynamicPackProofs
import LinkReferenceDynamicZeroProofs

/-! Follow a packed input fragment into the decoded PT_TLS template.
The section's zero tail uses the template's memory size, even if an
ordinary file-backed section starts at the very same address. -/
namespace LinkReference.Dynamic.Tls
open Relr.Elf Relr.Dynamic.Tls

variable {j : Job} {b : ByteArray} {files : List Batch.ObjectFile} {parts : List LinkObjects.Part}
  {g : Batch.Group} {x : Packing.Piece}

private theorem aligned (c : Certificate j b) (piece : g.piece ∈ j.pieces)
    (al : x.addr % max 1 x.part.alignment = 0)
    (div : g.piece.align % max 1 x.part.alignment = 0) :
    (addr (plan j).spots g.piece.label + x.addr) % max 1 x.part.alignment = 0 := by
  obtain ⟨_,_,pos,h,_⟩ := c.covered.2 g.piece piece
  rw [pos] at h
  have base := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero div) (Nat.dvd_of_mod_eq_zero h)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add base (Nat.dvd_of_mod_eq_zero al))

theorem initialized (c : Certificate j b) (made : Batch.pack files parts ".tdata" 0 = .ok g)
    (piece : g.piece ∈ j.pieces) (live : x ∈ g.slots) :
    let base := addr (plan j).spots g.piece.label
    let pos := base - c.mod.segment.vaddr + x.addr
    (base+x.addr) % max 1 x.part.alignment = 0 ∧
    ∃ f s, files[x.part.block.id/LinkIndex.stride]? = some f ∧
      f.info.sections[x.part.block.id%LinkIndex.stride]? = some s ∧
      ∀ i < x.part.size, (template b c.mod.segment)[pos+i]? = some (bytes f.data (s.start+i)) := by
  obtain ⟨_,bound,al,div,f,s,file,sec,raw⟩ := (Batch.packed made).2.2 x live
  have init : ∀ k, LinkArrays.code k ≠ 8 := by
    rintro (_ | f)
    · decide
    · cases f <;> decide
  have data : g.piece.sec.kind ≠ 8 := by
    unfold Batch.pack at made
    simp only at made
    split at made
    · obtain ⟨_,_,made⟩ := Relr.Dynamic.Dir.bound made
      obtain ⟨_,_,made⟩ := Relr.Dynamic.Dir.bound made
      cases made
      exact init _
    · contradiction
  obtain ⟨_,_,_,_,_,_,span⟩ := c.covered.2 g.piece piece
  rw [ite_eq_right (by omega)] at span
  have len := span.2.2.2
  refine ⟨aligned c piece al div,f,s,file,sec,?_⟩
  intro i lt
  have hi : x.addr+i < g.piece.sec.size := by unfold Packing.Piece.stop at bound; omega
  have byte := template_bytes c piece hi
  rw [ite_eq_right (by omega),raw i lt] at byte
  simpa [Nat.add_assoc] using byte

theorem zero (c : Certificate j b) (made : Batch.packGroup files parts 0 ".tbss" = .ok g)
    (piece : g.piece ∈ j.pieces) (live : x ∈ g.slots) :
    let base := addr (plan j).spots g.piece.label
    let pos := base - c.mod.segment.vaddr + x.addr
    (base+x.addr) % max 1 x.part.alignment = 0 ∧
    ∀ i < x.part.size, (template b c.mod.segment)[pos+i]? = some 0 := by
  have h : g.piece.sec.kind = 8 ∧ x.stop ≤ g.piece.sec.size ∧
      x.addr % max 1 x.part.alignment = 0 ∧ g.piece.align % max 1 x.part.alignment = 0 := by
    unfold Batch.packGroup at made
    simp only [beq_self_eq_true,Bool.or_true,ite_true] at made
    obtain ⟨piece,ok,made⟩ := Relr.Dynamic.Dir.bound made
    cases made
    obtain ⟨_,_,kind,_,_,bounds⟩ := Batch.packedZero ok
    exact ⟨kind,bounds _ live⟩
  obtain ⟨kind,bound,al,div⟩ := h
  refine ⟨aligned c piece al div,?_⟩
  intro i lt
  have hi : x.addr+i < g.piece.sec.size := by unfold Packing.Piece.stop at bound; omega
  simpa [kind,Nat.add_assoc] using template_bytes c piece hi

/-- Both symbol rebasing and the provider reader use the offset
of the same section in the same input file. -/
theorem symbol (c : Certificate j b) {groups : List Batch.Group} {i k : Nat}
    {s t : Objects.Symbol} (made : Batch.rebase groups i s = .ok t)
    (row : j.exports[k]? = some ⟨t,none,false⟩) (tls : t.kind = 6) (leaf : j.imports = []) :
    let m := (plan j).spots
    let label := ((j.pieces.find? (·.sec.index == t.sect)).map Piece.label).getD ""
    ∃ p slot, Batch.locate groups (s.sect + LinkIndex.stride * i) = .ok (p,slot) ∧
      t.sect = p.sec.index ∧ t.size = s.size ∧ slot.addr + s.value + s.size ≤ slot.stop ∧
      c.mod.defs[k]? = some ⟨s.name,t.info,t.other,index m label,
        addr m label - c.mod.segment.vaddr + slot.addr + s.value⟩ := by
  obtain ⟨p,y,found,sec,value,name,size,bound⟩ := Batch.symbolOffset made
  rw [value,size] at bound
  refine ⟨p,y,found,sec,size,bound,?_⟩
  have h := exported c row tls leaf
  simpa [value,name,Nat.add_assoc] using h

end LinkReference.Dynamic.Tls
