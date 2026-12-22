import LinkPicPropertyProofs
import LinkReferenceIndexWords
import LinkReferenceArrayProofs

/-! Check the links between the allocated dynamic sections directly in
the ELF section directory. The removable static symbol table, its strings,
any extended indices and the section name table follow them. -/
namespace LinkReference.Pic
open LinkObjects LinkPlan Packing Relr.Elf Relr.Elf.Objects

def LookupLinked (b : ByteArray) :=
  let read := fun i => readSection b 8 i (number b 40 8 + i*64)
  let inside := fun i => 0 < i ∧ i + 3 < sectionCount b
  ∃ str sym dyn hash, inside str ∧ inside sym ∧ inside dyn ∧ inside hash ∧
    (read str).kind = 3 ∧ (read sym).kind = 11 ∧ (read sym).link = str ∧
    (read dyn).kind = 6 ∧ (read dyn).link = str ∧
    (read hash).kind = 5 ∧ (read hash).link = sym ∧
    ∀ i, inside i → (read i).kind = 4 → (read i).link = sym

private theorem allocated {j : Job} {pos : Nat} (plain : j.options.script = none)
    (parts : LookupParts j) {name : String} (key : name ∈ [".dynamic",".dynstr",".dynsym",".hash"]) :
    LinkReserved.ascii name ∈ (outputTables j pos).allocated.map AllocSection.name := by
  obtain ⟨p,mem,n⟩ := List.mem_map.mp (parts (List.mem_map_of_mem key))
  obtain ⟨s,m,rfl⟩ := slot_for mem
  have output := List.mem_of_getElem? (slot_section m).1
  have group : s.output.placed.group ∈ (design j).groups := by
    rw [← output_groups]
    exact List.mem_map_of_mem output
  simp only [design,proposed,plain,ordinary] at group
  have canonical := (Arrays.group ((List.mergeSort_perm _ _).mem_iff.mp group)).2.2 _ (slot_member m)
  refine List.mem_map.mpr ⟨linkedRow (outputs j) 0 s.output,
    List.mem_append_left _ (List.mem_map_of_mem output),canonical.symm.trans ?_⟩
  rw [n]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at key
  rcases key with rfl | rfl | rfl | rfl <;> decide

variable {b : ByteArray} {t : OutputTables}

private theorem row (file : Present b (t.cellsWithHeaders (pieHeaders t))) {i s}
    (slot : t.allocated[i]? = some s) :
    readSection b 8 (i+1) (t.shoff+(i+1)*64) =
      (pieHeader (pieIndex t ".dynstr") (pieIndex t ".dynsym") s).sectionAt (i+1) := by
  have lt := (List.getElem?_eq_some_iff.mp slot).choose
  refine (OutputTables.rowWith file ?_).1
  rw [pieHeaders,List.getElem?_append_left (by simp [lt])]
  simp only [List.getElem?_cons_succ,List.getElem?_map,slot,Option.map_some]

private theorem found (file : Present b (t.cellsWithHeaders (pieHeaders t))) {name : String}
    (mem : LinkReserved.ascii name ∈ t.allocated.map AllocSection.name) :
    let i := pieIndex t name
    (0 < i ∧ i + 3 < t.count) ∧
      ∃ s, s.name = LinkReserved.ascii name ∧ readSection b 8 i (t.shoff+i*64) =
        (pieHeader (pieIndex t ".dynstr") (pieIndex t ".dynsym") s).sectionAt i := by
  have lt := List.idxOf_lt_length_iff.mpr mem
  have atName := List.getElem?_eq_some_iff.mpr ⟨lt,List.getElem_idxOf lt⟩
  rw [List.getElem?_map,Option.map_eq_some_iff] at atName
  obtain ⟨s,slot,n⟩ := atName
  simp only [List.length_map] at lt
  exact ⟨by unfold pieIndex OutputTables.count; omega,s,n,row file slot⟩

private theorem rela (s : AllocSection) (str sym : Nat) :
    (pieHeader str sym s).kind = 4 → (pieHeader str sym s).link = sym := by
  have other : LinkArrays.code s.array ≠ 4 := by
    cases s.array with
    | none => decide
    | some f => cases f <;> decide
  have basic : (OutputTables.allocatedHeader s).kind ≠ 4 := by
    cases tag : s.content with
    | attributes => simp [OutputTables.allocatedHeader,tag]
    | input note =>
      cases note <;> cases z : s.zeroFill <;> simp [OutputTables.allocatedHeader,tag,z,other]
  simp only [pieHeader]
  repeat' split
  all_goals simp [basic]

private theorem lookup_written {j : Job} {e d n} (plain : j.options.script = none)
    (parts : LookupParts j) (file : (pieDirectory j e d n).Present b) : LookupLinked b := by
  let t := outputTables j (noteStart j + 56)
  have header := (Present.append (Present.append (Present.append file.2).1).1).1
  have off : number b 40 8 = t.shoff := header ⟨40,8,t.shoff⟩ (by simp [elfHeader,t])
  have raw : number b 60 2 = countField t.count :=
    header ⟨60,2,countField t.count⟩ (by simp [elfHeader,t])
  have cells : Present b (t.cellsWithHeaders (pieHeaders t)) := (Present.append file.2).2
  have count := OutputTables.section_count cells (by rfl) off raw
  obtain ⟨str,_,ns,rs⟩ := found cells (allocated plain parts (name := ".dynstr") (by simp))
  obtain ⟨sym,_,ny,ry⟩ := found cells (allocated plain parts (name := ".dynsym") (by simp))
  obtain ⟨dyn,_,nd,rd⟩ := found cells (allocated plain parts (name := ".dynamic") (by simp))
  obtain ⟨hash,_,nh,rh⟩ := found cells (allocated plain parts (name := ".hash") (by simp))
  unfold LookupLinked
  rw [off,count]
  refine ⟨_,_,_,_,str,sym,dyn,hash,?_⟩
  dsimp only
  rw [rs,ry,rd,rh]
  simp only [pieHeader,ns,ny,nd,nh]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  rintro (_ | i) ⟨pos,lt⟩
  · exact (Nat.lt_irrefl 0 pos).elim
  by_cases inRows : i < t.allocated.length
  · rw [row cells (List.getElem?_eq_getElem inRows)]
    exact rela _ _ _
  have idx : i = t.allocated.length := by
    unfold OutputTables.count at lt
    cases h : t.wide <;> simp [h] at lt <;> omega
  subst i
  have slot : (pieHeaders t)[t.allocated.length+1]? = some t.symtab := by
    simp [pieHeaders]
  rw [(OutputTables.rowWith cells slot).1]
  exact fun h => nomatch h

/-- The dynamic directory and dynamic symbol table link to the allocated
strings. The hash table and every RELA section link to the dynamic symbols. -/
theorem link_tables {opts : Options} {r : Request}
    (ok : link opts r = .ok b) (pie : opts.pie = true) : LookupLinked b := by
  obtain ⟨_,_,_,_,_,_,_,plain,_,parts,file⟩ := linked_directory ok pie
  exact lookup_written plain parts file

end LinkReference.Pic
