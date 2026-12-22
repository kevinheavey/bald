import LinkReferencePPC64Omit

/-! A fully bypassed slot has no remaining users. An empty header
is witnessed by program headers, including in stripped executables. -/
namespace LinkReference.Arch.Infer.PowerOmit
open LinkObjects

theorem empty_load {b addr} (ok : emptyLoad b addr) :
    ∃ h ∈ loads b, h.flags = 6 ∧ h.segment.kind = 1 ∧ h.segment.vaddr = addr ∧
      h.segment.filesz = 0 ∧ h.segment.memsz = 0 := by
  simp only [emptyLoad,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨h,m,⟨⟨⟨f,k⟩,v⟩,files⟩,mem⟩ := ok
  exact ⟨h,m,f,k,v,files,mem⟩

theorem only_pointer {p t} (ok : eligible p t) :
    t.size = 8 ∧ t.labels = [] ∧ t.block.sites = [] ∧ t.block.retain = false ∧
    (∃ r, p.rows.filter (·.owner == t.block.id) = [r] ∧
      r.code = 38 ∧ r.offset = 0 ∧ r.width = 8) ∧
    (∃ r ∈ p.rows, r.code = 48 ∧ r.width = 4) ∧
    ∀ r ∈ p.rows, ∀ d, r.winner p.job = some d → d.sectionId ≠ t.block.id := by
  simp only [eligible,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    List.isEmpty_iff,List.any_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨size,_⟩,_⟩,ret⟩,labels⟩,sites⟩,len⟩,ptr⟩,low⟩,all⟩ := ok
  refine ⟨size,labels,sites,ret,?_,low,?_⟩
  · obtain ⟨r,mem,⟨⟨owner,c⟩,off⟩,w⟩ := ptr
    have slot : r ∈ p.rows.filter (·.owner == t.block.id) :=
      List.mem_filter.mpr ⟨mem,by simp [owner]⟩
    obtain ⟨s,eq⟩ := List.length_eq_one_iff.mp len
    rw [eq,List.mem_singleton] at slot
    exact ⟨r,slot.symm ▸ eq,c,off,w⟩
  · intro r mem d winner
    specialize all r mem
    simpa [winner] using all

end LinkReference.Arch.Infer.PowerOmit
