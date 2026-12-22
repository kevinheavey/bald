import LinkStaticInputs
import LinkReferenceOrigin

/-! The byte-oriented readers and writer use ordinary ELF objects
after selection. Check that adapting a symbol spelling left the
relocation payloads and selected definitions at their original indices. -/
namespace LinkReference.StaticVersion
open LinkObjects Relr.Elf Relr.Elf.Objects

theorem rewrite_checked {vs b f out} (ok : rewrite vs b f = .ok out) :
    (out = b ∧ ∀ s ∈ f.symbols.toList, spelling vs s = s.name) ∨
    ∃ g, readInfoAs 8 1 out = .ok g ∧ g.table = f.table ∧ g.symbols.size = f.symbols.size ∧
      (∀ x y, (x,y) ∈ f.symbols.toList.zip g.symbols.toList →
        y = {x with name := spelling vs x}) ∧
      (∀ s ∈ f.sections.toList, s.index ≠ f.table → s.kind ≠ 0 → s.kind ≠ 8 →
        payload s b = payload s out) := by
  unfold rewrite at ok
  split at ok
  · rename_i same
    cases ok
    exact .inl ⟨rfl,fun s m => eq_of_beq (List.all_eq_true.mp same s m)⟩
  obtain ⟨_,_,next⟩ := bind_read ok
  obtain ⟨g,read,next⟩ := bind_read next
  obtain ⟨_,cert,last⟩ := bind_read next
  cases last
  have h := checked cert
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  refine .inr ⟨g,read,h.1.1.1,h.1.1.2,?_,?_⟩
  · exact fun x y m => (row_spelling (h.1.2 (x,y) m)).1
  · intro s m name present init
    simpa [unchanged,name,present,init] using h.2 s m

end LinkReference.StaticVersion
