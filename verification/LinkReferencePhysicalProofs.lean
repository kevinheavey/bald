import LinkReferenceSpec

/-! Read a script's requested load address from an audited file. -/
namespace LinkReference
open LinkObjects Relr.Elf Packing

/-- Even in the absence of a section directory there is an actual
program header whose physical address translates the whole output.
The read uses the candidate's own program table offset and stride. -/
theorem Mapping.physical {j l b machine} (ok : Mapping j l b machine)
    {src : String} (script : j.options.script = some src) (atClause : src.contains "AT")
    {p : Plan j.parts} (ran : ScriptLayout.replay src j (ScriptLayout.tableSize b) = some p)
    {g a v} (row : g ∈ p.groups) (base : g.requested = some a) (addr : g.load = some v) :
    ∃ i < number b 56 2,
      let pos := number b 32 8 + i * number b 54 2
      let s := (readProgram b i).segment
      s.kind = 1 ∧ number b (pos+4) 4 = g.perm ∧ s.vaddr ≤ a ∧
        number b (pos+24) 8 + a = v + s.vaddr ∧
        finish a g.parts g.padding ≤ s.vaddr + s.memsz ∧
        if g.zero then s.vaddr + s.filesz ≤ a else finish a g.parts g.padding ≤ s.vaddr + s.filesz := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,physical,_⟩ := ok.1
  obtain ⟨h,mem,sound⟩ := physical src script atClause p ran g row a base v addr
  obtain ⟨i,inRange,rfl⟩ := List.mem_map.mp mem
  exact ⟨i,List.mem_range.mp inRange,sound⟩

end LinkReference
