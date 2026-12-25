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
  obtain ⟨_,_,last⟩ := bind_read next
  cases last
  obtain ⟨v,m,row⟩ := List.mem_flatMap.mp h
  obtain ⟨rfl,name⟩ := joined_source row
  exact ⟨m,name⟩

/-- Without a flavor the linker follows GNU ld. Every admitted request
for a versioned name reaches the same definition under the LLD rules.
If LLD has none, joining all the spellings gives the same result. -/
theorem bindings_agree {vs rs requests as n v} (ok : bindings none vs rs requests = .ok as)
    (wanted : n ∈ requests) (selected : v ∈ vs) (spelled : v.spells n) :
    as = gnuAliases vs rs ∧
      reached as rs n = if (reached (lldAliases vs) rs n).isNone then
        reached (sharedAliases vs) rs n else reached (lldAliases vs) rs n := by
  unfold bindings at ok
  simp only [reduceCtorEq,beq_iff_eq,ite_false] at ok
  obtain ⟨_,_,next⟩ := bind_read ok
  obtain ⟨_,cert,last⟩ := bind_read next
  cases last
  have all : requests.all (agrees vs rs) = true := by simpa using checked cert
  have h := List.all_eq_true.mp all n wanted
  have found : (vs.any fun v => v.spells n) = true := List.any_eq_true.mpr ⟨v,selected,spelled⟩
  exact ⟨rfl,by simpa [agrees,found] using h⟩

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
  obtain ⟨_,_,last⟩ := bind_read last
  obtain ⟨_,_,last⟩ := bind_read last
  cases last
  have h := checked cert
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  refine .inr ⟨g,read,h.1.1.1,h.1.1.2,?_,?_⟩
  · exact fun x y m => (row_spelling (h.1.2 (x,y) m)).1
  · intro s m name present init
    simpa [unchanged,name,present,init] using h.2 s m

end LinkReference.StaticVersion
