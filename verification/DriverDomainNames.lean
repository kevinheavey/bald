import DriverGnuDomain
import ShortDecodeProofs
import SystemLinkOfferProofs
import SystemLinkTraces

/-! Section names in the raw GNU slice, through the whole-link object reader. -/
namespace LinkReference.Equivalence.DriverDomainNames
open DriverGnuDomain SystemLink CoreLink Relr.Elf

attribute [local irreducible] number bytes Short.num Short.byte Short.text

def permitted : List String :=
  [".text", ".data", ".rodata", ".bss", ".strtab", ".shstrtab", ".symtab", ".rela.text"]

/-- The raw check compares individual bytes. The reader stops at the first
zero, so the spelling must also be free of interior zeros. -/
private theorem spelling {b : ByteArray} {start size index : Nat} {s : String}
    (allowed : s ∈ permitted)
    (check : (index + s.length < size && bytes b (start + index + s.length) == 0 &&
      s.toList.zipIdx.all fun (c,i) => bytes b (start + index + i) == c.toNat) = true) :
    Short.text b (start + index) = letters s := by
  have clean : ∀ t ∈ permitted, 0 ∉ letters t := by
    have h : permitted.all (fun t => !(letters t).contains 0) = true := by decide +kernel
    simpa using h
  simp only [Bool.and_eq_true, beq_iff_eq, Short.byte_eq] at check
  have atByte (j : Nat) (lt : j < (letters s).length) :
      Short.byte b (start + index + j) = (letters s)[j] := by
    have hj : j < s.toList.length := by simpa only [letters, List.length_map] using lt
    have m : (s.toList[j],j) ∈ s.toList.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj)
    simpa only [letters, List.getElem_map, beq_iff_eq] using List.all_eq_true.mp check.2 _ m
  rw [Short.text_until check.1.2 (by omega), Nat.add_sub_cancel_left]
  · apply List.ext_getElem
    · simp [letters, String.length_toList]
    · intro j _ lt
      simpa only [List.getElem_map, List.getElem_range] using atByte j lt
  · intro i le lt
    have hj : i - (start + index) < (letters s).length := by simp [letters, String.length_toList]; omega
    have eq := atByte _ hj
    rw [Nat.add_sub_of_le le] at eq
    rw [eq]
    exact fun zero => clean s allowed (zero ▸ List.getElem_mem hj)

/-- The null row has no spelling check. Its flags must be zero. -/
private theorem row {b : ByteArray} {start size pos : Nat} {name : String}
    (small : smallSection b start size pos = true)
    (read : letters name = Short.text b (start + number b pos 4)) :
    (number b (pos+4) 4 = 0 ∧ number b (pos+8) 8 = 0) ∨ name ∈ permitted := by
  have take (s : String) (h : s ∈ permitted)
      (test : (number b pos 4 + s.length < size &&
        bytes b (start + number b pos 4 + s.length) == 0 &&
        s.toList.zipIdx.all fun (c,i) => bytes b (start + number b pos 4 + i) == c.toNat) = true) :
      name ∈ permitted := by
    rw [letters_injective (read.trans (spelling h test))]
    exact h
  simp only [smallSection, Bool.and_eq_true] at small
  replace small := small.2
  split at small <;> try simp only [Bool.and_eq_true, Bool.or_eq_true] at small
  · exact .inl ⟨by assumption, eq_of_beq small.1⟩
  · rcases small with ((h | h) | h)
    · exact .inr (take ".text" (by decide) h.2)
    · exact .inr (take ".data" (by decide) h.2)
    · exact .inr (take ".rodata" (by decide) h.2)
  · exact .inr (take ".bss" (by decide) small.2)
  · rcases small.2 with h | h
    · exact .inr (take ".strtab" (by decide) h)
    · exact .inr (take ".shstrtab" (by decide) h)
  · exact .inr (take ".symtab" (by decide) small.1.1.1.1.2)
  · exact .inr (take ".rela.text" (by decide) small.1.1.1.1.2)
  · contradiction

variable {path : String} {b : ByteArray} {o : ObjectFile}

private theorem machine (raw : regular b = true) : Machine.ofFile b = some .x86 := by
  simp only [regular, DriverGnuDomain.header, Bool.and_eq_true, beq_iff_eq, and_assoc] at raw
  obtain ⟨_,_,_,_,width,endian,_,_,_,code,_⟩ := raw
  have fmt : Format.of b = {} := by
    unfold Format.of
    rw [width,endian]
    rfl
  unfold Machine.ofFile
  rw [fmt]
  dsimp only
  rw [show Format.number {} b 18 2 = 62 from code]
  rfl

/-- Reader success is the only premise beyond the raw domain. Even if the
null header points at an arbitrary string, it cannot supply allocated data. -/
theorem sectionName (raw : regular b = true) (read : ObjectFile.read path b = .ok o)
    (i : Nat) (lt : i < o.sections.size) :
    (i = 0 ∧ o.sections[i]!.kind = 0 ∧ o.sections[i]!.alloc = false) ∨
      o.sections[i]!.name ∈ permitted := by
  obtain ⟨_,seen⟩ := ObjectFile.read_reads read
  have x86 := Option.some.inj (seen.machine.symm.trans (machine raw))
  have ok := label_ok read
  cases decode : ObjectFile.decode b with
  | error => rw [decode] at ok; cases ok
  | ok f =>
  rw [decode] at ok
  cases Except.ok.inj ok
  obtain ⟨info,d⟩ := Short.decoded decode x86
  change i < f.sections.size at lt
  rw [d.sections.1] at lt
  obtain ⟨s,atRow,same⟩ := d.sections.2 i lt
  rw [d.tables.sections, Array.size_map, Array.size_range] at lt
  have ext := d.tables.extents (Short.row b i)
    (by rw [d.tables.sections]; exact Array.mem_map_of_mem (Array.mem_range.mpr lt))
  simp only [regular, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at raw
  obtain ⟨_,_,few,_,_,_,_,_,_,_,index,_,_,_,_,each⟩ := raw
  have count : number b 60 2 ≠ 0 := by omega
  have simple : number b 62 2 ≠ 0xffff := by omega
  simp only [Short.readSections, ← Short.num_eq, count, simple, ↓reduceIte,
    Array.size_map, Array.size_range] at lt atRow
  rw [Array.getElem?_map, Array.getElem?_range, ite_eq_left lt, Option.map_some] at atRow
  cases atRow
  have name := same.name
  simp only [Short.readSection, ← Short.num_eq] at name
  rcases row (List.all_eq_true.mp each i (List.mem_range.mpr lt)) name with ⟨zero,flags⟩ | h
  · have kind : (Short.row b i).kind = 0 := by
      simp only [Short.row, Format.readSection, Short.usual_number, ← Short.num_eq, Nat.mul_comm i 64]
      exact zero
    have first : i = 0 := ext.resolve_right (fun e => e.2.1 kind) |>.1
    refine .inl ⟨first,same.kind.trans ?_,same.loaded.trans ?_⟩
    · simp only [Short.readSection, ← Short.num_eq, zero]
    · simp only [Short.Section.loaded, Short.readSection, ← Short.num_eq, flags]
      rfl
  · exact .inr h

theorem absent (raw : regular b = true) (read : ObjectFile.read path b = .ok o)
    (i : Nat) (lt : i < o.sections.size) :
    (o.sections[i]!.alloc = true → Frames.named o.sections[i]! = false) ∧
    Traces.named o.sections[i]! = false := by
  rcases sectionName raw read i lt with ⟨_,_,dead⟩ | ordinary
  · simp [Traces.named, dead]
  have noFrame : ".eh_frame" ∉ permitted := by decide
  have noTrace : ".sframe" ∉ permitted := by decide
  have ne (s : String) (h : s ∉ permitted) : o.sections[i]!.name ≠ s :=
    fun e => h (e ▸ ordinary)
  simp [Frames.named, Traces.named, ne _ noFrame, ne _ noTrace]

#print axioms sectionName
#print axioms absent
end LinkReference.Equivalence.DriverDomainNames
