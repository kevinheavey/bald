import LinkReferenceWinners

/-! Symbol-free inputs have section contents but cannot contribute
to name resolution. This also rules out lazy extraction by any mode. -/
namespace LinkReference
open LinkObjects LinkResolve Relr.Elf.Objects

theorem anonymous {file b u f} (ok : unitFile file b .reference = .ok u)
    (read : readInfoAs 8 1 b = .ok f) (absent : f.table = 0) :
    f.symbols.size = 0 ∧ u.object.defs = [] ∧ u.object.refs = [] ∧
    ∀ mode live pool, ¬ Pull mode live pool u.object := by
  obtain ⟨g,md,decoded,parsed,obj,_⟩ := unit_parts ok
  rw [read] at decoded
  cases decoded
  have decl := declarations parsed
  have empty : f.symbols.size = 0 := by
    rcases decl.zero with h | ⟨sym,slot,_⟩
    · exact h.2.1
    have raw := tables read
    obtain ⟨st,_,atSt,kind,_⟩ := raw.symbol slot
    have bounds := input_extent read (Array.mem_toList_iff.mpr (Array.mem_of_getElem? atSt)) (by omega)
    have idx := (raw.2.2.1 f.table st atSt).2.1
    omega
  have rows : declarationRows file f = [] := by
    have none : f.symbols.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using empty)
    rw [declarationRows,none]
    rfl
  rw [obj]
  refine ⟨empty,by simp [decl.definitions,rows],by simp [decl.references,rows],?_⟩
  rintro mode live pool ⟨d,⟨_,_,_,x,mem,_⟩,_⟩
  simp [decl.definitions,rows] at mem

end LinkReference
