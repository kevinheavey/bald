import DriverDomainTotals
import DriverDomainNames

/-! Read the layout limits from the same ELF directory that bounds the
input counts. In particular a NOBITS size need not fit in the file. -/
namespace LinkReference.Equivalence.DriverBudgetPair
open DriverGnuDomain DriverDomainTotals SystemLink SystemLink.Stages
open Relr.Elf (number)

attribute [local irreducible] Relr.Elf.number Short.num

/-- Binding may change symbols. Keep the original section directory,
machine and bytes and do not add symbol slots. -/
structure Input (disk : CoreLink.Files) (f : ObjectFile) : Prop where
  direct : Direct disk f.path
  original : ∃ b raw, disk.read f.path = some b ∧ ObjectFile.read f.path b = .ok raw ∧
    f.bytes = b ∧ f.sections = raw.sections ∧ f.machine = raw.machine ∧
    f.symbols.size ≤ raw.symbols.size

variable {disk : CoreLink.Files} {f : ObjectFile}

theorem Input.charged (h : Input disk f) : Charged disk f := by
  obtain ⟨b,o,d,r,bytes,secs,_,syms⟩ := h.original
  obtain ⟨_,read⟩ := ObjectFile.read_reads r
  exact ⟨b,o,d,r,by simp [secs],syms,by simp [read.bytes,bytes]⟩

theorem Input.plain (h : Input disk f) (i : Nat) (lt : i < f.sections.size)
    (live : f.sections[i]!.alloc = true) : Frames.named f.sections[i]! = false := by
  obtain ⟨b,o,d,r,_,secs,_⟩ := h.original
  obtain ⟨_,_,_,_,found,reg⟩ := h.direct
  cases Option.some.inj (d.symm.trans found)
  rw [secs] at lt live ⊢
  exact (DriverDomainNames.absent reg r i lt).1 live

variable {limit alignment : Nat}

private theorem limits (large : 1048576 ≤ limit) (aligned : 4096 ≤ alignment) {b : ByteArray} {names len pos : Nat}
    (ok : smallSection b names len pos = true) :
    number b (pos+32) 8 ≤ (if number b (pos+4) 4 == 8 then limit else b.size) ∧
    max 1 (number b (pos+48) 8) ≤ alignment := by
  simp only [smallSection,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨size,align⟩,extent⟩,_⟩ := ok
  split <;> simp only [beq_iff_eq] at * <;> omega

private theorem rows (large : 1048576 ≤ limit) (aligned : 4096 ≤ alignment) {b : ByteArray} {info : Relr.Elf.Objects.FileInfo}
    (reg : regular b = true) (dec : Short.Decoded b f info) :
    64 * f.sections.size ≤ b.size ∧ b.size ≤ limit ∧
    ∀ i, i < f.sections.size →
      let d := f.sections[i]!
      d.index = i ∧ d.size ≤ (if d.zero then limit else b.size) ∧ d.align ≤ alignment := by
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at reg
  obtain ⟨_,size,_,_,_,_,_,_,_,end_,index,_,_,_,_,each⟩ := reg
  have nz : number b 60 2 ≠ 0 := by omega
  have count : f.sections.size = number b 60 2 := by
    rw [dec.sections.1,dec.tables.sections,Array.size_map,Array.size_range]
    simp [Short.readSections,← Short.num_eq,nz]
  refine ⟨by omega,by omega,?_⟩
  intro i hi
  obtain ⟨s,slot,row⟩ := dec.sections.2 i (dec.sections.1 ▸ hi)
  have lt := Nat.lt_of_lt_of_eq hi count
  have lim := limits large aligned (List.all_eq_true.mp each i (List.mem_range.mpr lt))
  refine ⟨row.index,?_⟩
  simp only [Contribution.zero,row.size,row.kind,row.align]
  simp only [Short.readSections,← Short.num_eq,nz,↓reduceIte,Array.getElem?_map,
    Array.getElem?_range,lt,Option.map_some,Option.some.injEq] at slot
  subst s
  simpa only [Short.readSection,← Short.num_eq] using lim

/-- Section indices, table coverage and the per-section bounds come from
the reader. Alignment zero in the directory becomes one. -/
theorem Input.bounds (h : Input disk f) (large : 1048576 ≤ limit)
    (aligned : 4096 ≤ alignment) :
    DriverInputBounds.regular f limit alignment = true ∧
    ∀ i, i < f.sections.size → f.sections[i]!.index = i := by
  obtain ⟨b,o,d,r,bytes,secs,mach,_⟩ := h.original
  obtain ⟨_,_,_,_,found,reg⟩ := h.direct
  cases Option.some.inj (d.symm.trans found)
  have x86 : Machine.ofFile b = some .x86 := by
    simp only [regular,header,Bool.and_eq_true,beq_iff_eq,and_assoc] at reg
    obtain ⟨_,_,_,_,wide,little,_,_,_,arch,_⟩ := reg
    have fmt : Relr.Elf.Format.of b = {} := by simp [Relr.Elf.Format.of,wide,little]
    simp only [Machine.ofFile,fmt,show Relr.Elf.Format.number {} b 18 2 = 62 from arch]
    rfl
  obtain ⟨_,read⟩ := ObjectFile.read_reads r
  have m := Option.some.inj (read.machine.symm.trans x86)
  have ok := label_ok r
  cases dec : ObjectFile.decode b with
  | error => rw [dec] at ok; cases ok
  | ok raw =>
    rw [dec] at ok
    cases Except.ok.inj ok
    obtain ⟨_,decoded⟩ := Short.decoded dec m
    obtain ⟨table,size,each⟩ := rows large aligned reg decoded
    simp only [DriverInputBounds.regular,bytes,secs,mach,Bool.and_eq_true,
      decide_eq_true_eq,beq_iff_eq]
    refine ⟨⟨⟨⟨m,table⟩,size⟩,?_⟩,fun i hi => (each i hi).1⟩
    apply Array.all_eq_true_iff_forall_mem.mpr
    intro c mem
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp mem
    have row := (each i hi).2
    simpa only [getElem!_pos raw.sections i hi,Bool.and_eq_true,decide_eq_true_eq] using row

#print axioms Input.bounds
end LinkReference.Equivalence.DriverBudgetPair
