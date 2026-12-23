import LinkReferenceDynamicIbt
import LinkReferencePropertyProofs

/-! The GNU properties of two sets of libraries. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application
open Relr.Elf
open Relr.Dynamic.Mixed (Image)

/-- Each nonempty descriptor list is decoded from a unique, read-only
PT_GNU_PROPERTY, including when the section table is absent. -/
def Published (o : Image) (rows : LinkProperty.Rows) :=
  if rows.isEmpty then (loads o.src.bytes).filter PropertyAudit.property = []
  else ∃ p, (loads o.src.bytes).filter PropertyAudit.property = [p] ∧
    PropertyAudit.Valid o.src.bytes p ∧
    LinkProperty.decode o.src.bytes p.segment.offset p.segment.filesz = .ok rows

private theorem published {o : Image} {rows : LinkProperty.Rows} (ok : Ibt.Advertised rows o) :
    Published o rows := by
  have read := ok.1
  cases eq : PropertyAudit.program rows o.src.bytes with
  | error e => simp [eq,Except.toOption] at read
  | ok result =>
    have success := eq
    unfold PropertyAudit.program at eq
    obtain ⟨_,_,eq⟩ := LinkObjects.bind_read eq
    dsimp only at eq
    unfold Published
    split at eq
    · rename_i empty
      obtain ⟨_,yes,_⟩ := LinkObjects.bind_read eq
      have h := LinkObjects.checked yes
      simp [empty] at h ⊢
      exact h.1
    rename_i nonempty
    simp only [nonempty]
    split at eq
    case h_2 => cases eq
    obtain ⟨_,_,eq⟩ := LinkObjects.bind_read eq
    obtain ⟨_,_,eq⟩ := LinkObjects.bind_read eq
    obtain ⟨_,_,eq⟩ := LinkObjects.bind_read eq
    cases eq
    obtain ⟨p,single,matchSeg,valid,words⟩ := PropertyAudit.observed success
    exact ⟨p,single,valid,by rwa [matchSeg]⟩

/-- Libraries at the same position of the search have the same properties. -/
theorem properties {ls rs : List Image} (ok : Ibt.Same ls rs) {o : Image} {i : Nat} (row : ls[i]? = some o) :
    ∃ other rows, rs[i]? = some other ∧ o.dir.soname = other.dir.soname ∧ Published o rows ∧ Published other rows := by
  obtain ⟨other,pos,name,rows,_,l,r⟩ := ok.2 (i,o) (List.mk_mem_indexed_iff_getElem?.mpr row)
  exact ⟨other,rows,pos,name,published l,published r⟩

end LinkReference.Dynamic.RuntimeCompare.Application
