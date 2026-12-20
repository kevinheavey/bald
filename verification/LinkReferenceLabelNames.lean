import LinkReferenceConstants
import LinkReferenceTables
import LinkReferencePool

/-! Discharge the non-NUL obligation of the output name pools
using the actual input symbol slots and section-name reads. -/
namespace LinkReference
open LinkObjects Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096

private theorem no_nul {b p e n} (h : StringBytes b p e n) : 0 ∉ n := by
  intro m
  obtain ⟨i,bound,zero⟩ := List.getElem_of_mem m
  exact (h.2.2.2 i bound).2 zero

def PartNames (p : Part) := 0 ∉ p.name ∧ ∀ s ∈ p.symbols, 0 ∉ s.1.name

private theorem names {b idx f md sec p}
    (rows : Tables b f)
    (ok : readPart idx b .reference f md sec = .ok (some (p,[]))) : PartNames p := by
  unfold readPart at ok
  split at ok
  · simp [pure,Except.pure] at ok
  obtain ⟨name,read,next⟩ := bind_read ok
  split at next
  · obtain ⟨_,_,bad⟩ := bind_read next
    simp [pure,Except.pure] at bad
  obtain ⟨_,_,more⟩ := bind_read next
  obtain ⟨⟨sites,sizes⟩,_,h⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  refine ⟨no_nul (string_iff.mp read),?_⟩
  intro label mem
  obtain ⟨⟨k,s⟩,atIndex,eq⟩ := List.mem_filterMap.mp mem
  have found : f.symbols[k]? = some s := by simpa using List.mk_mem_indexed_iff_getElem?.mp atIndex
  obtain ⟨_,_,_,_,_,_,_,row,_⟩ := rows.symbol found
  split at eq <;> try contradiction
  cases eq
  exact no_nul row.2.1

theorem part_names {r : Request} {j : Job} (ok : prepare r = .ok j) :
    ∀ p ∈ j.parts, PartNames p := by
  obtain ⟨_,_,_,_,parts⟩ := prepared ok
  intro p m
  obtain ⟨_,_,_,_,_,file,_,_,_,_,_,⟨_,_,raw⟩,_⟩ := parts p m
  exact names (tables file) raw

theorem slot_names {r : Request} {j : Job} (ok : prepare r = .ok j) {s : Slot}
    (m : s ∈ slots j) : PartNames s.part :=
  part_names ok s.part (by rw [← (layout_exact j).1]; exact List.mem_map_of_mem m)

theorem label_names {r : Request} {j : Job} (ok : prepare r = .ok j)
    {sym : Symbol} (m : sym ∈ labels j) : 0 ∉ sym.name := by
  rcases List.mem_append.mp m with m | assign
  · rcases List.mem_append.mp m with m | constant
    · obtain ⟨⟨i,s⟩,slot,label⟩ := List.mem_flatMap.mp m
      obtain ⟨⟨raw,info⟩,mem,eq⟩ := List.mem_filterMap.mp label
      dsimp only at eq
      split at eq <;> try contradiction
      cases eq
      exact (slot_names ok (List.snd_mem_of_mem_indexed slot)).2 _ mem
    obtain ⟨a,mem,eq⟩ := List.mem_filterMap.mp constant
    split at eq <;> try contradiction
    cases eq
    obtain ⟨_,_,parsed⟩ := prepared_inputs ok
    obtain ⟨_,_,_,_,_,file,row,_⟩ := ((parse_constants parsed a).mp mem).1
    obtain ⟨_,_,_,_,_,_,_,raw,_⟩ := (tables file).symbol row
    exact no_nul raw.2.1
  split at assign <;> try contradiction
  simp only [List.mem_singleton] at assign
  subst sym
  change 0 ∉ settingName
  decide

end LinkReference
