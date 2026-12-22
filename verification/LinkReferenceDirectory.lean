import LinkReferenceLabelNames

/-! The header and symbol cells of the executable can be read back by
the shared ELF reader. This is a property of the output byte array. -/
namespace LinkReference
open LinkObjects Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def SectionHeader.sectionAt (h : SectionHeader) (i : Nat) : Section :=
  ⟨i,h.kind,h.flags,h.start,h.size,h.link,h.info,h.stride⟩

def Symbol.decoded (s : Symbol) : Objects.Symbol :=
  ⟨s.name,s.shndx,s.info,s.other,s.value,s.size⟩

def Symbol.raw (s : Symbol) : Objects.Symbol :=
  {s.decoded with sect := sectionField s.shndx}

namespace OutputTables
variable {b : ByteArray} {t : OutputTables}

def sections (t : OutputTables) :=
  (t.headers.indexed.map fun (i,h) => h.sectionAt i).toArray

def st (t : OutputTables) := t.symtab.sectionAt (t.allocated.length+1)
def strings (t : OutputTables) := t.strtab.sectionAt (t.allocated.length+2)
def sectionNames (t : OutputTables) := t.shstrtab.sectionAt (t.count-1)
def indices (t : OutputTables) := t.indexHeader.sectionAt (t.allocated.length+3)

def decoded (t : OutputTables) : FileInfo :=
  ⟨t.sections,t.allocated.length+1,(t.symbols.map Symbol.decoded).toArray⟩

theorem rowWith {i h hs} (ok : Present b (t.cellsWithHeaders hs)) (pos : hs[i]? = some h) :
    let p := t.shoff + i*64
    readSection b 8 i p = h.sectionAt i ∧ number b (p+16) 8 = h.addr ∧
      number b (p+48) 8 = h.alignment ∧ number b p 4 = nameOffset h.name t.nameList := by
  intro p
  have cell : Present b (h.cells t.nameList p) := by
    intro c m
    exact ok.append.2 c (List.mem_flatMap.mpr
      ⟨(i,h),List.mk_mem_indexed_iff_getElem?.mpr pos,m⟩)
  simp only [Present,SectionHeader.cells,SectionHeader.row,sectionCells,List.forall_mem_cons] at cell
  obtain ⟨name,kind,flags,addr,start,size,link,info,align,stride,_⟩ := cell
  refine ⟨?_,addr,align,name⟩
  simp only [readSection,kind,flags,start,size,link,info,stride]
  rfl

theorem row {i h} (ok : Present b t.cells) (pos : t.headers[i]? = some h) :
    let p := t.shoff + i*64
    readSection b 8 i p = h.sectionAt i ∧ number b (p+16) 8 = h.addr ∧
      number b (p+48) 8 = h.alignment ∧ number b p 4 = nameOffset h.name t.nameList :=
  rowWith ok pos

theorem header_count (t : OutputTables) : t.headers.length = t.count := by
  cases h : t.wide <;> simp [headers,indexHeaders,h,count]

theorem read_sections (ok : Present b t.cells) :
    ((List.range t.count).toArray.map fun i =>
      readSection b 8 i (t.shoff+i*64)) = t.sections := by
  apply Array.ext (by simp [sections,header_count])
  intro i _ bound
  have lt : i < t.headers.length := by simpa [sections] using bound
  simpa only [sections,Array.getElem_map,List.getElem_toArray,List.getElem_range,
    List.getElem_map,List.getElem_indexed] using (row ok (List.getElem?_eq_getElem lt)).1

theorem section_slot {i : Nat} {h : SectionHeader} (slot : t.headers[i]? = some h) :
    t.sections[i]? = some (h.sectionAt i) := by
  simp only [sections,List.getElem?_toArray,List.getElem?_map,List.indexed,
    List.getElem?_indexedFrom,slot,Option.map_some,Nat.zero_add]

theorem strtab_slot (t : OutputTables) : t.sections[t.st.link]? = some t.strings := by
  apply section_slot
  change t.headers[t.allocated.length+2]? = _
  unfold headers
  simp

theorem shstrtab_slot (t : OutputTables) : t.sections[t.count-1]? = some t.sectionNames := by
  apply section_slot
  cases h : t.wide <;> simp [headers,indexHeaders,h,count]

/-- Neither program sections nor ELF string tables can be mistaken for
the symbol table or its parallel array of 32-bit section numbers. -/
private theorem metadata (t : OutputTables) (k : Nat) (kind : k = 2 ∨ k = 18) :
    t.sections.toList.filter (fun s => s.kind == k) =
      if k = 2 then [t.st] else if t.wide then [t.indices] else [] := by
  let basic := (t.firstHeader :: t.allocated.map allocatedHeader)
  have other : (basic.indexed.map fun (i,h) => h.sectionAt i).filter (fun s => s.kind == k) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro s mem
    obtain ⟨⟨i,h⟩,slot,rfl⟩ := List.mem_map.mp mem
    have m : h ∈ basic := List.snd_mem_of_mem_indexed slot
    rcases List.mem_cons.mp m with rfl | m
    · rcases kind with rfl | rfl <;> simp [firstHeader,nullHeader,SectionHeader.sectionAt]
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    cases tag : x.content with
    | attributes => rcases kind with rfl | rfl <;> simp [SectionHeader.sectionAt,allocatedHeader,tag]
    | input note =>
      cases note <;> cases zero : x.zeroFill <;> cases arr : x.array <;>
        rcases kind with rfl | rfl <;>
        simp [SectionHeader.sectionAt,allocatedHeader,tag,zero,arr,LinkArrays.code]
      all_goals cases ‹LinkArrays.Family› <;> decide
  let tail := [t.symtab,t.strtab] ++ t.indexHeaders ++ [t.shstrtab]
  have seq : t.headers = basic ++ tail := rfl
  rw [sections,seq,List.toList_toArray]
  have app : (basic ++ tail).indexed =
      basic.indexed ++ tail.indexedFrom basic.length := by
    simp [List.indexed,List.indexedFrom,List.zipIdx_append]
  rw [app,List.map_append,List.filter_append,other,List.nil_append]
  rw [show basic.length = t.allocated.length+1 by simp [basic]]
  cases high : t.wide <;> unfold tail indexHeaders <;> rw [high] <;>
    rcases kind with rfl | rfl <;> rfl

theorem one_table (t : OutputTables) :
    t.sections.toList.filter (fun s => s.kind == 2) = [t.st] :=
  metadata t 2 (.inl rfl)

theorem index_tables (t : OutputTables) :
    t.sections.toList.filter (fun s => s.kind == 18) = if t.wide then [t.indices] else [] :=
  metadata t 18 (.inr rfl)

theorem table_space (t : OutputTables) : t.shstr + (pool t.nameList).length ≤ t.shoff := by
  unfold shoff indexStart
  omega

theorem symbol_row {i : Nat} {s : Symbol} (ok : Present b t.cells) (space : t.shoff ≤ b.size)
    (pos : t.symbols[i]? = some s) (mem : s.name ∈ t.names ∨ s.name = []) (valid : 0 ∉ s.name) :
    readSymbol b 8 t.st t.strings i = .ok s.raw ∧
    number b (t.symoff+i*24+4) 1 = s.info ∧ number b (t.symoff+i*24+5) 1 = s.other := by
  have cell : Present b (symbolCells t.names (t.symoff+i*24) s) := by
    intro c m
    exact ok.append.1.append.1.append.1.append.1.append.2 c (List.mem_flatMap.mpr
      ⟨(i,s),List.mk_mem_indexed_iff_getElem?.mpr pos,m⟩)
  have length : t.str + (pool t.names).length ≤ b.size :=
    Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans t.table_space space)
  have text : nameAt b t.strings (nameOffset s.name t.names) = .ok s.name :=
    pool_read ok.append.1.append.1.append.1.append.2 length mem valid
  simp only [Present,symbolCells,symbolRow,List.forall_mem_cons] at cell
  obtain ⟨name,info,other,shndx,addr,size,_⟩ := cell
  refine ⟨?_,info,other⟩
  change (do
    let n ← nameAt b t.strings (number b (t.symoff+i*24) 4)
    pure (Objects.Symbol.mk n (number b (t.symoff+i*24+6) 2)
      (number b (t.symoff+i*24+4) 1) (number b (t.symoff+i*24+5) 1)
      (number b (t.symoff+i*24+8) 8) (number b (t.symoff+i*24+16) 8))) = _
  rw [name,text,shndx,info,other,addr,size]
  rfl

theorem section_name {i : Nat} {h : SectionHeader} (ok : Present b t.cells)
    (space : t.shoff ≤ b.size) (pos : t.headers[i]? = some h)
    (mem : h.name ∈ t.nameList ∨ h.name = []) (valid : 0 ∉ h.name) :
    nameAt b t.sectionNames (number b (t.shoff + i*64) 4) = .ok h.name := by
  rw [(row ok pos).2.2.2]
  exact pool_read ok.append.1.append.1.append.2 (Nat.le_trans t.table_space space) mem valid

end OutputTables
end LinkReference
