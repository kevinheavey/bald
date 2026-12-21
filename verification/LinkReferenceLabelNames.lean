import LinkReferenceConstants
import LinkReferenceWinners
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

def PartNames (p : Part) := 0 ∉ p.name ∧ ∀ s ∈ p.labels, 0 ∉ s.name

theorem part_labels {b idx f md sec p}
    (rows : Tables b f)
    (ok : readPart idx b .reference f md sec = .ok (some (p,[]))) :
    PartNames p ∧ p.labels = f.symbols.toList.filter (fun sym =>
      sym.sect == sec.index && !sym.name.isEmpty) := by
  unfold readPart at ok
  split at ok
  · simp [pure,Except.pure] at ok
  obtain ⟨name,read,next⟩ := bind_read ok
  split at next
  · obtain ⟨_,_,bad⟩ := bind_read next
    simp [pure,Except.pure] at bad
  obtain ⟨_,_,more⟩ := bind_read next
  obtain ⟨⟨sites,sizes⟩,_,rest⟩ := bind_read more
  obtain ⟨_,_,h⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  refine ⟨⟨no_nul (string_iff.mp read),?_⟩,rfl⟩
  intro label mem
  obtain ⟨k,slot⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp mem).1
  rw [Array.getElem?_toList] at slot
  obtain ⟨_,_,_,_,_,_,_,row,_⟩ := rows.symbol slot
  exact no_nul row.2.1

theorem part_names {r : Request} {j : Job} (ok : prepare r = .ok j) :
    ∀ p ∈ j.parts, PartNames p := by
  obtain ⟨_,_,_,_,parts⟩ := prepared ok
  intro p m
  rcases parts p m with ⟨c,mem,rfl⟩ | ⟨_,_,_,_,_,file,_,_,_,_,_,⟨_,_,raw⟩,_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,sym,_,_,raw,slot,_,_,_,_,_,_,_,name⟩ := common_origin ok mem
    obtain ⟨_,_,_,_,_,_,_,row,_⟩ := raw.symbol slot
    refine ⟨by change 0 ∉ ".bss".toList.map Char.toNat; decide,?_⟩
    intro s label
    obtain rfl := List.mem_singleton.mp label
    change 0 ∉ c.name
    rw [← name]
    exact no_nul row.2.1
  exact (part_labels (tables file) raw).1

theorem slot_names {r : Request} {j : Job} (ok : prepare r = .ok j) {s : Slot}
    (m : s ∈ slots j) : PartNames s.part :=
  part_names ok s.part (slot_part m)

theorem output_name {r : Request} {j : Job} (ok : prepare r = .ok j)
    {s : Packing.OutputSection} (m : s ∈ outputs j) : 0 ∉ s.placed.group.name := by
  have first : s.placed.group.first ∈ j.parts := by
    rw [← (Packing.ordinary_perm j.parts).mem_iff,← output_groups,List.flatMap_map]
    exact List.mem_flatMap.mpr ⟨s,m,List.mem_cons_self⟩
  unfold Packing.Group.name
  cases h : s.placed.group.rename with
  | none => exact (part_names ok _ first).1
  | some n => exact s.placed.group.clean n (by simp [h])

theorem label_names {r : Request} {j : Job} (ok : prepare r = .ok j)
    {sym : Symbol} (m : sym ∈ labels j) : 0 ∉ sym.name := by
  rcases List.mem_append.mp m with m | assign
  · rcases List.mem_append.mp m with m | constant
    · obtain ⟨s,slot,label⟩ := List.mem_flatMap.mp m
      obtain ⟨raw,mem,eq⟩ := List.mem_filterMap.mp label
      split at eq <;> try contradiction
      cases eq
      exact (slot_names ok slot).2 _ mem
    obtain ⟨a,mem,eq⟩ := List.mem_filterMap.mp constant
    split at eq <;> try contradiction
    cases eq
    obtain ⟨_,_,parsed⟩ := prepared_inputs ok
    obtain ⟨_,_,_,_,_,file,row,_⟩ := ((parse_constants parsed a).mp mem).1
    obtain ⟨_,_,_,_,_,_,_,raw,_⟩ := (tables file).symbol row
    exact no_nul raw.2.1
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp assign
  exact a.name.clean

end LinkReference
