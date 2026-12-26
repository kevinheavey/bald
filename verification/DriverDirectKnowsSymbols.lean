import DriverRegularKeepGroups
import LinkEvaluate

/-! The raw GNU restriction on st_shndx rules out tentative storage,
including the second COMMON encoding recognized by the reader. -/
namespace LinkReference.Equivalence.DriverDirectKnows
open SystemLink DriverGnuDomain Relr.Elf Relr.Elf.Objects

reach decoded from DriverRegularKeepGroups in LinkReference.Equivalence.DriverRegularKeep

private theorem smallIndex {b : ByteArray} {f : FileInfo} {i : Nat}
    {z : Relr.Elf.Objects.Symbol} (raw : regular b = true) (tabs : Short.Tables b f)
    (slot : f.symbols[i]? = some z) : z.sect < 0xff00 := by
  rcases tabs.symbols with ⟨empty,_⟩ | ⟨st,_,one,_,_,size,_,rows⟩
  · simp [empty] at slot
  have lt := (Array.getElem?_eq_some_iff.mp slot).1
  rw [size] at lt
  have sect := (rows i z slot).sect
  have found := Array.mem_filter.mp (show st ∈ _ from one.symm ▸
    (show st ∈ #[st] by simp))
  rw [tabs.sections] at found
  obtain ⟨j,hj,rfl⟩ := Array.mem_map.mp found.1
  have kind := eq_of_beq found.2
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq] at raw
  have nz := Nat.ne_of_gt (Nat.zero_lt_of_lt raw.1.1.1.1.1.2)
  have valid := Array.mem_range.mp hj
  simp [Short.readSections,← Short.num_eq,nz] at valid
  have ok := List.all_eq_true.mp raw.2 j (List.mem_range.mpr valid)
  simp only [Short.row,Format.readSection,Short.usual_number,Short.usual_address,
    ← Short.num_eq,Nat.mul_comm j 64] at kind lt sect
  simp only [smallSection,kind,Bool.and_eq_true,List.all_eq_true] at ok
  have bound := ok.2.2 i (List.mem_range.mpr lt)
  simp only [decide_eq_true_eq] at bound
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sect
  have small : number b (number b (number b 40 8 + 64*j + 8 + 2*8) 8 + 24*i + 6) 2 < 0xff00 := bound.1.2
  rcases sect with ⟨wide,_⟩ | ⟨_,eq,_⟩ | ⟨reserved,_⟩
  · omega
  · rw [eq]; exact small
  · rcases reserved with h | h | h <;> omega

theorem noCommon {b : ByteArray} {u : ObjectFile} {path : String}
    (raw : regular b = true) (read : ObjectFile.read path b = .ok u) :
    ∀ y ∈ u.symbols, y.location ≠ .common := by
  obtain ⟨f,d⟩ := decoded raw read
  intro y mem
  obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp mem
  rw [← getElem!_pos u.symbols i lt]
  have pos : i < f.symbols.size := d.count ▸ lt
  have slot := Array.getElem?_eq_getElem pos
  by_cases zero : i = 0
  · subst i
    rw [(d.empty _ slot).2]
    simp
  have bound := smallIndex raw d.tables slot
  rw [(d.symbols i _ slot zero).2.2.2.1]
  simp only [Short.placed,beq_iff_eq,Bool.or_eq_true]
  repeat' split
  all_goals simp
  omega

#print axioms noCommon
end LinkReference.Equivalence.DriverDirectKnows
