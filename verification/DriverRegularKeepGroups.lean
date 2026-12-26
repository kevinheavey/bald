import DriverDomainNames

/-! Recover the section facts used by the no-GC route from the checked
ELF headers. This uses the system reader, before any choice of sections. -/
namespace LinkReference.Equivalence.DriverRegularKeep
open DriverGnuDomain SystemLink Relr.Elf Relr.Elf.Objects

variable {path : String} {b : ByteArray} {obj : ObjectFile}

private theorem decoded (raw : regular b = true) (read : ObjectFile.read path b = .ok obj) :
    ∃ f, Short.Decoded b obj f := by
  have machine : Machine.ofFile b = some .x86 := by
    simp only [regular,DriverGnuDomain.header,Bool.and_eq_true,beq_iff_eq,and_assoc] at raw
    obtain ⟨_,_,_,_,word,little,_,_,_,arch,_⟩ := raw
    have form : Format.of b = {} := by simp [Format.of,word,little]
    unfold Machine.ofFile
    simp only [form,Format.number_little {} b 18 2 rfl,arch]
    rfl
  obtain ⟨_,seen⟩ := ObjectFile.read_reads read
  have x86 := Option.some.inj (seen.machine.symm.trans machine)
  have ok := label_ok read
  cases h : ObjectFile.decode b with
  | error => rw [h] at ok; cases ok
  | ok file =>
    rw [h] at ok
    cases Except.ok.inj ok
    obtain ⟨f,d⟩ := Short.decoded h x86
    exact ⟨f,d.tables,d.info,d.sections,d.count,d.symbols,d.empty,d.comdats,d.groups⟩

/-- The raw check covers every section in the directory the reader used.
In particular no SHT_GROUP row can enter the signature competition. -/
theorem noGroups (raw : regular b = true) (read : ObjectFile.read path b = .ok obj) :
    obj.comdats = [] := by
  obtain ⟨f,d⟩ := decoded raw read
  rw [d.comdats,List.map_eq_nil_iff]
  apply List.filter_eq_nil_iff.mpr
  intro s mem test
  have kind := eq_of_beq (Bool.and_eq_true_iff.mp test).1
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq] at raw
  have nz : number b 60 2 ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt raw.1.1.1.1.1.2)
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp mem
  rw [Array.getElem?_toList,d.tables.sections,Array.getElem?_map,Array.getElem?_range] at slot
  simp only [Short.readSections,Array.size_map,Array.size_range,← Short.num_eq,
    ite_eq_right nz] at slot
  split at slot
  · rename_i lt
    cases slot
    have check := List.all_eq_true.mp raw.2 i (List.mem_range.mpr lt)
    simp only [Short.row,Format.readSection,Short.usual_number,← Short.num_eq,
      Nat.mul_comm i 64] at kind
    simp [smallSection,kind] at check
  · contradiction

theorem headers (raw : regular b = true) (read : ObjectFile.read path b = .ok obj)
    (i : Nat) (lt : i < obj.sections.size) :
    obj.sections[i]!.index = i ∧ Live.consumed obj.sections[i]! = false ∧
      (obj.sections[i]!.alloc = true → Frames.named obj.sections[i]! = false) := by
  obtain ⟨_,d⟩ := decoded raw read
  obtain ⟨_,_,row⟩ := d.sections.2 i (d.sections.1 ▸ lt)
  obtain ⟨frame,trace⟩ := DriverDomainNames.absent raw read i lt
  refine ⟨row.index,?_,frame⟩
  rcases DriverDomainNames.sectionName raw read i lt with ⟨_,kind,_⟩ | allowed
  · simp [Live.consumed,kind,trace]
  have ne (s : String) (h : s ∉ DriverDomainNames.permitted) : obj.sections[i]!.name ≠ s :=
    fun eq => h (eq ▸ allowed)
  simp [Live.consumed,trace,ne propertyName (by decide),ne ".note.gnu.build-id" (by decide)]

#print axioms noGroups
#print axioms headers
end LinkReference.Equivalence.DriverRegularKeep
