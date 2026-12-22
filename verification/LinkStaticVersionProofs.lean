import LinkStaticInputs
import LinkReferenceOrigin

/-! The byte-oriented readers and writer use ordinary ELF objects
after selection. Check that adapting a symbol spelling left the
relocation payloads and selected definitions at their original indices. -/
namespace LinkReference.StaticVersion
open LinkObjects Relr.Elf Relr.Elf.Objects

private theorem joined_source {v s a} (h : a ∈ joined v s) :
    a.target = v ∧ (a.name = v.base ∨ a.name = v.exact) := by
  unfold joined at h
  rcases List.mem_append.mp h with h | h <;> split at h <;> simp_all

/-- Every redirected name is one of the two other spellings of a
default definition among the selected inputs. -/
theorem bindings_source {flavor vs rs requests as a} (ok : bindings flavor vs rs requests = .ok as)
    (h : a ∈ as) : a.target ∈ vs ∧ (a.name = a.target.base ∨ a.name = a.target.exact) := by
  unfold bindings at ok
  split at ok
  · cases ok
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp h
    exact ⟨m,.inl rfl⟩
  obtain ⟨_,_,next⟩ := bind_read ok
  split at next
  · cases next
    obtain ⟨v,m,row⟩ := List.mem_flatMap.mp h
    obtain ⟨rfl,name⟩ := joined_source row
    exact ⟨m,name⟩
  obtain ⟨_,_,last⟩ := bind_read next
  cases last
  obtain ⟨v,m,row⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at row
  rcases row with rfl | rfl
  · exact ⟨m,.inl rfl⟩
  · exact ⟨m,.inr rfl⟩

/-- Without a flavor, every admitted request for a versioned name
reaches the same definition under the GNU ld rules. It also does so
under the LLD rules unless LLD would report it as undefined. -/
theorem bindings_agree {vs rs requests as n v} (ok : bindings none vs rs requests = .ok as)
    (wanted : n ∈ requests) (selected : v ∈ vs) (spelled : v.spells n) :
    reached as rs n = reached (gnuAliases vs rs) rs n ∧
      (reached (lldAliases vs) rs n = none ∨
        reached as rs n = reached (lldAliases vs) rs n) := by
  unfold bindings at ok
  simp only [reduceCtorEq,beq_iff_eq,ite_false] at ok
  obtain ⟨_,_,next⟩ := bind_read ok
  obtain ⟨_,cert,last⟩ := bind_read next
  cases last
  have h := List.all_eq_true.mp (checked cert) n wanted
  have found : (vs.any fun v => v.spells n) = true := List.any_eq_true.mpr ⟨v,selected,spelled⟩
  simpa [agrees,found] using h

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
