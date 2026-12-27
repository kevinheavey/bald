import LinkReferenceDirectory

/-! Read both escape mechanisms back from the actual bytes of a static
ELF directory. Large counts, large string table indices and large symbol
section indices cross their respective thresholds independently. -/
namespace LinkReference.OutputTables
open LinkObjects Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {b : ByteArray} {t : OutputTables} {i : Nat} {s : Symbol}

theorem count_pos (t : OutputTables) : 0 < t.count := by
  unfold count
  omega

theorem section_count {hs : List SectionHeader} (ok : Present b (t.cellsWithHeaders hs))
    (first : hs[0]? = some t.firstHeader) (start : number b 40 8 = t.shoff)
    (countAt : number b 60 2 = countField t.count) : sectionCount b = t.count := by
  have size : number b (t.shoff+32) 8 = t.firstHeader.size := by
    simpa only [readSection,SectionHeader.sectionAt,Nat.zero_mul,Nat.add_zero,Nat.add_assoc,
      Nat.reduceMul,Nat.reduceAdd] using congrArg Section.size (rowWith ok first).1
  have pos := t.count_pos
  by_cases low : t.count < 0xff00 <;>
    simp [sectionCount,countAt,countField,low,start,size,firstHeader] <;> omega

theorem directory_fields (ok : Present b t.cells)
    (start : number b 40 8 = t.shoff)
    (countAt : number b 60 2 = countField t.count)
    (namesAt : number b 62 2 = nameField (t.count-1)) :
    sectionCount b = t.count ∧ Objects.sectionNames b = t.count-1 ∧ directoryEncoding b := by
  have zero : t.headers[0]? = some t.firstHeader := rfl
  have got := (row ok zero).1
  have size : number b (t.shoff+32) 8 = t.firstHeader.size := by
    simpa only [readSection,SectionHeader.sectionAt,Nat.zero_mul,Nat.add_zero,Nat.add_assoc,
      Nat.reduceMul,Nat.reduceAdd] using congrArg Section.size got
  have link : number b (t.shoff+40) 4 = t.firstHeader.link := congrArg Section.link got
  have pos := t.count_pos
  have sizeEq := section_count ok zero start countAt
  have nameEq : Objects.sectionNames b = t.count-1 := by
    by_cases low : t.count-1 < 0xff00 <;>
      simp [Objects.sectionNames,namesAt,nameField,low,start,link,firstHeader] <;> omega
  refine ⟨sizeEq,nameEq,?_⟩
  by_cases low : t.count < 0xff00 <;> by_cases names : t.count-1 < 0xff00 <;>
    simp [directoryEncoding,sizeEq,nameEq,countAt,namesAt,start,size,link,firstHeader,
      countField,nameField,low,names] <;> omega

def extra (t : OutputTables) := if t.wide then some t.indices else none

theorem read_index_table (ok : Present b t.cells) (start : number b 40 8 = t.shoff)
    (room : t.shoff ≤ b.size) : indexTable b t.sections t.st = .ok t.extra := by
  unfold indexTable
  rw [index_tables]
  cases w : t.wide with
  | false => simp only [extra,w]; rfl
  | true =>
    have slot : t.headers[t.allocated.length+3]? = some t.indexHeader := by
      simp [headers,indexHeaders,w]
    have align : number b (t.shoff+64*t.indices.index+48) 8 = 4 := by
      rw [Nat.mul_comm]
      exact (row ok slot).2.2.1
    have valid : t.indices.size = t.st.size / 24 * 4 := by
      change t.symbols.length*4 = t.symbols.length*24 / 24 * 4
      omega
    have aligned : t.indices.start % 4 = 0 := by
      change t.indexStart % 4 = 0
      unfold indexStart
      omega
    have bound : t.indices.start + t.indices.size ≤ b.size := by
      change t.indexStart + t.symbols.length*4 ≤ b.size
      simp only [shoff,w,ite_true] at room
      omega
    simp only [extra,w,ite_true,← valid,aligned,start,align,decide_eq_true bound,
      show t.indices.link = t.st.index from rfl,beq_self_eq_true]
    rfl

theorem index_word (ok : Present b t.cells) (fits : t.encodable)
    (pos : t.symbols[i]? = some s) :
    t.extra.elim 0 (fun h => number b (h.start+4*i) 4) = sectionWord s.shndx := by
  cases w : t.wide with
  | false =>
    have small : t.allocated.length < 0xff00 := by
      simp [wide] at w
      omega
    have allowed := List.all_eq_true.mp ((Bool.and_eq_true ..).mp fits).2 s (List.mem_of_getElem? pos)
    simp at allowed
    have low : s.shndx = inputAbs ∨ s.shndx < 0xff00 := by omega
    simp [extra,w,sectionWord,low]
  | true =>
    have words : Present b t.indexCells := ok.append.1.append.2
    have cell : Cell.mk (t.indexStart+i*4) 4 (sectionWord s.shndx) ∈ t.indexCells := by
      simp only [indexCells,w,ite_true]
      exact List.mem_map.mpr ⟨(i,s),List.mk_mem_indexed_iff_getElem?.mpr pos,rfl⟩
    simp only [extra,w,ite_true,Option.elim_some,Nat.mul_comm 4 i]
    exact words _ cell

theorem resolve_output {x : Option Section} {n : Nat}
    (word : x.elim 0 (fun h => number b (h.start+4*i) 4) = sectionWord n)
    (legal : n = inputAbs ∨ n < sectionCount b) :
    resolveIndex b x i (sectionField n) = .ok n := by
  unfold resolveIndex
  simp only [word]
  by_cases abs : n = inputAbs
  · subst n; rfl
  have inside := legal.resolve_left abs
  by_cases small : n < 0xff00
  · have plain : (n == 0xffff) = false := by simp; omega
    have raw : sectionField n = n := by simp [sectionField,abs,nameField,small]
    have side : sectionWord n = 0 := by simp [sectionWord,small]
    simp only [raw,side,plain,Bool.false_eq_true,ite_false,small,ite_true,decide_eq_true inside]
    rfl
  have large : n ≥ 0xff00 := by omega
  have raw : sectionField n = 0xffff := by simp [sectionField,abs,nameField,small]
  have side : sectionWord n = n := by simp [sectionWord,abs,small]
  simp only [raw,side,beq_self_eq_true,ite_true,decide_eq_true large,decide_eq_true inside]
  rfl

theorem indexed_row (ok : Present b t.cells) (fits : t.encodable)
    (countAt : sectionCount b = t.count) (pos : t.symbols[i]? = some s)
    (raw : readSymbol b 8 t.st t.strings i = .ok s.raw) :
    indexedSymbol b t.st t.strings t.extra i = .ok s.decoded := by
  have allowed := List.all_eq_true.mp ((Bool.and_eq_true ..).mp fits).2 s (List.mem_of_getElem? pos)
  simp at allowed
  have legal : s.shndx = inputAbs ∨ s.shndx < sectionCount b := by
    rw [countAt,count]
    omega
  have read := resolve_output (index_word ok fits pos) legal
  rw [indexedSymbol,raw]
  change (do
    let index ← resolveIndex b t.extra i (sectionField s.shndx)
    pure {s.decoded with sect := index}) = .ok s.decoded
  rw [read]
  rfl

end LinkReference.OutputTables
