import DriverDomainRela

namespace LinkReference.Equivalence.DriverDomainRela
open DriverGnuDomain Relr.Elf Relr.Elf.Objects SystemLink
open LinkObjects (rowOffsets tablesFor offsetsOf)
open StaticRelocations (row width)

variable {b : ByteArray} {f : FileInfo} {s t : Section} {d : SystemLink.Contribution}

def decode (b : ByteArray) (p : Nat) := Reloc.ofCrel (row b p)

private theorem block (h : Table b t) :
    SystemLink.Reader.active (SystemLink.Reader.rows b b f t) =
      ((List.range (t.size/24)).map fun i => t.start + i*24).map (decode b) := by
  rw [SystemLink.Reader.rows,ite_eq_right (by rw [h.kind]; decide),SystemLink.Reader.active,
    List.filter_eq_self.mpr,SystemLink.Reader.ordinary,List.map_map,List.map_map]
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,decode,Nat.mul_comm i 24]
  · intro r mem
    simp only [SystemLink.Reader.ordinary,List.mem_map] at mem
    obtain ⟨_,⟨i,hi,rfl⟩,rfl⟩ := mem
    change (number b (t.start+24*i+8) 4 != 0) = true
    rw [h.code i (List.mem_range.mp hi)]
    decide

/-- Same order, including duplicate rows and multiple tables for one section.
No entry disappears in the system reader's NONE filter. -/
theorem ordered (reg : regular b = true) (tabs : Short.Tables b f) (s : Section) :
    directoryRows b b f f s.index = (rowOffsets f s).map (decode b) := by
  have same : (f.sections.toList.filter fun t => t.relocations && t.info == s.index) =
      tablesFor f s := by simp only [tablesFor,Bool.and_comm]
  rw [directoryRows,same,rowOffsets,offsetsOf,List.map_flatMap]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro t ht
  obtain ⟨mem,test⟩ := List.mem_filter.mp ht
  simp only [Bool.and_eq_true] at test
  have table := directory reg tabs mem test.2
  rw [ite_eq_left (beq_iff_eq.mpr table.kind)]
  exact block table

structure Ordered (b : ByteArray) (f : FileInfo) (s : Section) (d : SystemLink.Contribution) : Prop where
  rows : d.relocs.toList = (rowOffsets f s).map (decode b)
  fields : ∀ p ∈ rowOffsets f s, Field b p

theorem input (reg : regular b = true) (tabs : Short.Tables b f)
    (sectionRead : InputSection .x86 b f s d) (live : d.alloc = true ∨ d.kind = 7) :
    Ordered b f s d := by
  have read := sectionRead.readRows (sectionRead.kind ▸ live)
  have rows := SystemLink.Reader.agreement (unchanged reg tabs) (fun _ m => (tables_listed m).1) read
  rw [Short.tables_same] at rows
  exact ⟨rows.trans (ordered reg tabs s),fun _ m => (offsets reg tabs m).1⟩

theorem Ordered.atIndex (h : Ordered b f s d) {k : Nat} {r : Reloc}
    (slot : d.relocs[k]? = some r) :
    ∃ p, (rowOffsets f s)[k]? = some p ∧ Field b p ∧ r = decode b p ∧
      r.code = 2 ∧ width r.code = .ok 4 ∧
      Machine.rule .x86 r.code = some (.whole .relative 4 .signed) := by
  rw [← Array.getElem?_toList,h.rows,List.getElem?_map] at slot
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp slot
  have field := h.fields p (List.mem_iff_getElem?.mpr ⟨k,hp⟩)
  exact ⟨p,hp,field,rfl,field.code,field.width,field.rule⟩

private theorem machine (reg : regular b = true) : Machine.ofFile b = some .x86 := by
  simp only [regular,DriverGnuDomain.header,Bool.and_eq_true,beq_iff_eq,and_assoc] at reg
  obtain ⟨_,_,_,_,word,little,_,_,_,arch,_⟩ := reg
  have form : Format.of b = {} := by simp [Format.of,word,little]
  unfold Machine.ofFile
  simp only [form,Format.number_little {} b 18 2 rfl,arch]
  rfl

/-- Only successful system parsing and a section that reads relocations
are required. No assumption on selection, the older parser or output. -/
theorem direct {disk : CoreLink.Files} {path : String} {o : ObjectFile} {n : Nat}
    (source : Direct disk path) (read : disk.read path = some b)
    (parsed : ObjectFile.read path b = .ok o) (at_ : o.sections[n]? = some d)
    (live : d.alloc = true ∨ d.kind = 7) :
    ∃ f s, Reads path b f o ∧ f.sections[n]? = some s ∧ Ordered b f s d := by
  obtain ⟨_,_,_,x,hx,reg⟩ := source
  cases Option.some.inj (hx.symm.trans read)
  obtain ⟨f,reads⟩ := ObjectFile.read_reads parsed
  have x86 := Option.some.inj (reads.machine.symm.trans (machine reg))
  obtain ⟨s,slot,sectionRead⟩ := reads.sections.2 n d at_
  have info := reads.info
  rw [x86] at info sectionRead
  exact ⟨f,s,reads,slot,input reg (Short.readInfo_tables info) sectionRead live⟩

theorem selected {file raw : ObjectFile} {n : Nat} (reg : regular file.bytes = true)
    (sel : Selected file raw f) (at_ : file.sections[n]? = some d)
    (live : d.alloc = true ∨ d.kind = 7) :
    ∃ s, f.sections[n]? = some s ∧ s.index = n ∧ Ordered file.bytes f s d := by
  obtain ⟨_,_,s,slot,index,sectionRead⟩ := DriverPCNumber.sectionAt sel at_
  exact ⟨s,slot,index,input reg sel.retained.decoded.tables sectionRead live⟩

#print axioms ordered
#print axioms Ordered.atIndex
#print axioms direct
#print axioms selected
end LinkReference.Equivalence.DriverDomainRela
