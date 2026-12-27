import ObjectNames
import ReturnsSections

/-! Section numbers at the successful GNU object_file boundary. The scan
uses from_usize_unchecked, read_group uses index, and member words pass
through a separate transparent bytemuck cast (Ids). -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse.DriverObjectIdBridge
open bald_input_types (SectionId)
open bald_input_parse_groups
open Relr.Elf.Objects (FileInfo readInfoAs)

/-- The two Rust operations agree on the same machine index. -/
def Converts (k : Nat) (id : SectionId) : Prop :=
  ∃ i : Std.Usize, i.val = k ∧ SectionId.from_usize_unchecked i = ok id ∧ SectionId.index id = ok i

theorem Converts.value {k id} (h : Converts k id) : id.val = k := by
  obtain ⟨_,val,_,back⟩ := h
  exact (number_ok back).symm.trans val

/-- Both translations return the narrowing cast. Debug mode first asserts
that the index fits. -/
theorem convert {i : Std.Usize} (lt : i.val < 2^32) : ∃ id, Converts i.val id := by
  obtain ⟨id,make⟩ := id_returns lt
  refine ⟨id,i,rfl,make,?_⟩
  have cast : (UScalar.cast .U32 i : Std.U32) = id := by
    unfold SectionId.from_usize_unchecked at make
    repeat (peel make with a eq)
    exact (same eq).trans (same make)
  have val : id.val = i.val := by
    rw [← cast,UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt lt
  unfold SectionId.index
  rw [show (UScalar.cast .Usize id : Std.Usize) = i from UScalar.eq_of_val_eq ((widened id).trans val)]

/-- The actual slice lookup and the reference lookup name the same row,
even if the parser repaired its alignment. -/
def AtSection (sections : Slice bald_elf_abi.Shdr) (f : FileInfo) (k : Nat) (id : SectionId) : Prop :=
  Converts k id ∧ ∃ i x s, SectionId.index id = ok i ∧ Slice.index_usize sections i = ok x ∧
    f.sections[k]? = some s ∧ s.index = k ∧ BaldStage.SameSection (shdr x) s

variable {σ : Type} [Foreign σ] {d : Slice Std.U8} {hs : bald_input_parse_tables.Headers}
  {scan : bald_input_parse_tables.SectionScan} {t : bald_input_parse_tables.SymbolTables}
  {a : bald_input_types.ObjectFile (σ := σ)} {f : FileInfo}

theorem limits (ob : ObjectOf d hs scan t a) (read : readInfoAs 8 1 (bytes d.val) = .ok f)
    (size : (bytes d.val).size < 2^32) :
    0 < a.sections.val.length ∧ a.sections.val.length = f.sections.size ∧
    64 + 64 * a.sections.val.length ≤ d.val.length ∧ a.sections.val.length < 2^32 := by
  rw [bytes_size] at size
  have head := (header_of read).1
  have pos := head.count
  have start := head.start
  have fits := ob.headers.sections.fits
  rw [← ob.repaired.length_eq]
  have count := ob.headers.count
  exact ⟨by omega,(rows_agree ob.headers (LinkObjects.tables read)).1,by omega,by omega⟩

theorem at_row {sections : Slice bald_elf_abi.Shdr} {k : Nat} {id x y s b p}
    (conv : Converts k id) (here : sections.val[k]? = some y) (repair : y = x ∨ Repaired x y)
    (get : f.sections[k]? = some s) (index : s.index = k) (row : Row b p x s) :
    AtSection sections f k id := by
  refine ⟨conv,?_⟩
  obtain ⟨i,val,_,back⟩ := conv
  refine ⟨i,y,s,back,?_,get,index,?_⟩
  · simp only [Slice.index_usize,Slice.getElem?_Usize_eq,val,here]
  · obtain ⟨_,b,c,d,e,f,g,h⟩ := same_kind repair
    exact ⟨by simp only [shdr,b]; exact row.kind,by simp only [shdr,c]; exact row.flags,by simp only [shdr,d]; exact row.start,
      by simp only [shdr,e]; exact row.size,by simp only [shdr,f]; exact row.link,by simp only [shdr,g]; exact row.info,
      by simp only [shdr,h]; exact row.stride⟩

theorem section_at (ob : ObjectOf d hs scan t a) (read : readInfoAs 8 1 (bytes d.val) = .ok f)
    (size : (bytes d.val).size < 2^32) {k : Nat} (lt : k < a.sections.val.length) :
    ∃ id, AtSection a.sections f k id := by
  obtain ⟨i,val⟩ : ∃ i : Std.Usize, i.val = k :=
    ⟨Std.UScalar.ofNatCore k (Nat.lt_trans lt a.sections.len.hBounds),Std.UScalar.ofNatCore_val_eq _⟩
  obtain ⟨id,conv⟩ := convert (i := i) (by rw [val]; exact lt.trans (limits ob read size).2.2.2)
  rw [val] at conv
  have here := List.getElem?_eq_getElem lt
  obtain ⟨x,s,repair,get,index,row⟩ := section_read ob (LinkObjects.tables read) here
  exact ⟨id,at_row conv here repair get index row⟩

variable [Calls σ]

/-- Every section has a lossless ID. Each returned group member has a
nonzero index and points to the corresponding reference section. -/
theorem object_sections (layouts : Layouts σ) {par storage options} {nm : Str}
    (gnu : options.lld = false)
    (validation : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (ids : Ids σ) (size : (bytes d.val).size < 2^32)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a)))
    (read : readInfoAs 8 1 (bytes d.val) = .ok f) :
    (∀ k < f.sections.size, ∃ id, AtSection a.sections f k id) ∧
    (∃ first last, AtSection a.sections f 0 first ∧ AtSection a.sections f (f.sections.size - 1) last) ∧
    ∀ g ∈ a.comdat_groups.val, ∀ id ∈ g.members.val,
      1 ≤ id.val ∧ id.val < f.sections.size ∧ AtSection a.sections f id.val id := by
  obtain ⟨hs,scan,t,ob,_,keys,lookup,o,record,ct,_,groups,_⟩ := object_run layouts gnu run read
  obtain ⟨pos,count,_,few⟩ := limits ob read size
  have all := fun k (lt : k < a.sections.val.length) => section_at ob read size lt
  obtain ⟨first,start⟩ := all 0 pos
  obtain ⟨last,stop⟩ := all (f.sections.size - 1) (by omega)
  refine ⟨fun k lt => all k (by omega),⟨first,last,start,stop⟩,?_⟩
  rw [groups.groups]
  intro g mem id member
  rcases comdats_read (groups.storage ▸ validation) groups.run with ⟨_,empty⟩ | ⟨ps,words,kept,_,_,each⟩
  · simp [empty] at mem
  obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨len,paired⟩ := List.forall₂_iff_get.mp each
  obtain ⟨n,row,_,call⟩ := paired j (by omega) lt
  obtain ⟨_,_,w,_,_,_,saved⟩ := read_group_ok ids (by rw [groups.sections]; exact few) call
  have found : id.val ∈ (w.val.drop 1).map (·.val) := by
    rw [← saved.members]
    exact List.mem_map_of_mem member
  obtain ⟨v,in_,eq⟩ := List.mem_map.mp found
  have inside := saved.inside v in_
  rw [groups.sections,eq] at inside
  obtain ⟨other,at_⟩ := all id.val inside.2
  have sameId : other = id := UScalar.eq_of_val_eq at_.1.value
  exact ⟨inside.1,by omega,sameId ▸ at_⟩

#print axioms Converts.value
#print axioms convert
#print axioms limits
#print axioms at_row
#print axioms section_at
#print axioms object_sections
end bald_input_parse.DriverObjectIdBridge
