import LinkReferenceReadback

/-! The on-disk section-name, symbol and section directories of a
constructed or checked executable, including null entries. -/
namespace LinkReference
open LinkObjects Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Use the on-disk string table index, section table offset and entry size. -/
def readHeader (b : ByteArray) (f : FileInfo) (i : Nat) :
    ResultOf (Name × Section × Nat × Nat) := do
  let some strings := f.sections[sectionNames b]? | throw "missing output section names"
  let some s := f.sections[i]? | throw "missing output section"
  let p := number b 40 8 + i * number b 58 2
  let name ← nameAt b strings (number b p 4)
  return (name,s,number b (p+16) 8,number b (p+48) 8)

variable {r : Request} {j : Job} {b : ByteArray}

private theorem header_names (ok : prepare r = .ok j) (h : SectionHeader)
    (m : h ∈ (outputTables j).headers) :
    (h.name ∈ (outputTables j).nameList ∨ h.name = []) ∧ 0 ∉ h.name := by
  open OutputTables in
    simp only [headers,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with (rfl | row) | ((rfl | rfl) | idx) | rfl
  · exact ⟨.inr rfl,by simp [OutputTables.firstHeader,OutputTables.nullHeader]⟩
  · obtain ⟨s,mem,rfl⟩ := List.mem_map.mp row
    refine ⟨.inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem mem))),?_⟩
    rcases List.mem_append.mp mem with payload | metadata
    · obtain ⟨out,inside,rfl⟩ := List.mem_map.mp payload
      exact output_name ok inside
    rcases List.mem_append.mp metadata with metadata | attributes
    case inr =>
      unfold attributeSections at attributes
      split at attributes
      · contradiction
      obtain rfl := List.mem_singleton.mp attributes
      change 0 ∉ LinkReserved.ascii ".riscv.attributes"
      decide
    unfold propertySections at metadata
    split at metadata
    · contradiction
    obtain rfl := List.mem_singleton.mp metadata
    change 0 ∉ LinkProperty.name
    decide
  case inr.inl.inr =>
    unfold OutputTables.indexHeaders at idx
    split at idx
    next wide =>
      obtain rfl := List.mem_singleton.mp idx
      refine ⟨.inl (List.mem_append_right _ (by simp [wide,OutputTables.indexHeader])),?_⟩
      change 0 ∉ OutputTables.indexName
      decide
    contradiction
  all_goals
    refine ⟨.inl (List.mem_append_left _ (List.mem_append_right _ ?_)),?_⟩
    all_goals simp only [OutputTables.symtab,OutputTables.strtab,OutputTables.shstrtab] <;> decide

theorem read_header (ok : prepare r = .ok j) (image : Executable j b)
    {i : Nat} {h : SectionHeader} (slot : (outputTables j).headers[i]? = some h) :
    readHeader b (outputTables j).decoded i = .ok (h.name,h.sectionAt i,h.addr,h.alignment) := by
  let t := outputTables j
  have cells : Present b t.cells := (Present.append image.1.2).2
  have space : t.shoff ≤ b.size := by rw [image.1.1]; exact Nat.le_add_right ..
  obtain ⟨mem,valid⟩ := header_names ok h (List.mem_of_getElem? slot)
  have text := OutputTables.section_name cells space slot mem valid
  obtain ⟨_,addr,alignment,_⟩ := OutputTables.row cells slot
  have start : number b 40 8 = t.shoff :=
    headRead (c := ⟨40,8,(directory j).shoff⟩) image (by simp [elfHeader])
  have stride : number b 58 2 = 64 := headRead (c := ⟨58,2,64⟩) image (by simp [elfHeader])
  change readHeader b t.decoded i = _
  have atSlot : t.sections[i]? = some (h.sectionAt i) := OutputTables.section_slot slot
  have names : sectionNames b = t.count-1 := (directory_encoding image).2.1
  simp only [readHeader,OutputTables.decoded,names,OutputTables.shstrtab_slot,atSlot,
    start,stride,text,addr,alignment]
  rfl

def DirectoryCorrect (j : Job) (b : ByteArray) :=
  let t := outputTables j
  readInfoAs 8 2 b = .ok t.decoded ∧
  t.sections[t.decoded.table]? = some t.st ∧ t.sections[t.st.link]? = some t.strings ∧
  (∀ s, s ∈ t.symbols.tail ↔ s ∈ labels j) ∧
  (∀ i s, t.symbols[i]? = some s →
    t.decoded.symbols[i]? = some s.decoded ∧
    number b (t.st.start + i*24 + 4) 1 = s.info ∧ number b (t.st.start + i*24 + 5) 1 = s.other ∧
    (i < t.st.info ↔ s.decoded.binding = 0)) ∧
  ∀ i h, t.headers[i]? = some h →
    readHeader b t.decoded i = .ok (h.name,h.sectionAt i,h.addr,h.alignment)

theorem directory_correct (ok : prepare r = .ok j) (image : Executable j b) :
    DirectoryCorrect j b := by
  let t := outputTables j
  refine ⟨readback ok image,?_,t.strtab_slot,fun _ => output_labels j,?_,fun _ _ m => read_header ok image m⟩
  · apply OutputTables.section_slot
    change t.headers[t.allocated.length+1]? = some t.symtab
    simp [OutputTables.headers]
  intro i s pos
  obtain ⟨_,info,other⟩ := output_symbol ok image pos
  refine ⟨?_,info,other,global_boundary pos⟩
  simp [OutputTables.decoded,pos]

theorem link_directory (ok : link r = .ok b) :
    ∃ j, prepare r = .ok j ∧ DirectoryCorrect j b := by
  obtain ⟨j,h,image⟩ := link_correct ok
  exact ⟨j,h,directory_correct h image⟩

theorem checked_directory (ok : check r b) :
    ∃ j, prepare r = .ok j ∧ DirectoryCorrect j b := by
  obtain ⟨j,h,image⟩ := (check_iff ..).mp ok
  exact ⟨j,h,directory_correct h image⟩

end LinkReference
