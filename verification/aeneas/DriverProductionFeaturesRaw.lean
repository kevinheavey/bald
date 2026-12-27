import ParseReads
import DriverDomainSymbolKinds

/-! Apply the GNU byte checks at the section and symbol offsets used by
the translated parser. No reference selection, binding or lookup by name. -/
open Aeneas Aeneas.Std Result LinkBytes bald_input_parse
namespace LinkReference.Equivalence.DriverProductionFeatures
open DriverGnuDomain DriverDomainSymbolKinds
open Relr.Elf (number)
open bald_input_parse.bald_elf_abi (Shdr)

private theorem byte (b : ByteArray) (i : Nat) : number b i 1 = Relr.Elf.bytes b i := by
  rw [Short.num_eq,Short.byte_num,Short.byte_eq]

private theorem directory {b : ByteArray} (reg : regular b = true) :
    Plain b ∧ Relr.Elf.Objects.sectionCount b = number b 60 2 := by
  simp only [regular,DriverGnuDomain.header,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] at reg
  obtain ⟨_,_,_,_,wide,little,_,_,_,arch,_,_,_,_,_,_,base,_,index,_⟩ := reg
  have pos := Nat.zero_lt_of_lt index
  have count : Relr.Elf.Objects.sectionCount b = number b 60 2 := by
    simp [Relr.Elf.Objects.sectionCount,Nat.ne_of_gt pos]
  exact ⟨⟨by rw [byte,wide],by rw [byte,little],arch,by omega,by rw [count]; omega⟩,count⟩

variable {d : Slice Std.U8} {hs : bald_input_parse_tables.Headers}

private theorem rawSection (reg : regular (bytes d.val) = true) (headers : HeadersOf d hs)
    {j : Nat} {x : Shdr} (get : hs.sections.val[j]? = some x) :
    let b := bytes d.val
    let p := number b 40 8 + j*64
    (∃ names len, smallSection b names len p = true) ∧
      x.sh_type.val = number b (p+4) 4 ∧ x.sh_offset.val = number b (p+24) 8 ∧
      x.sh_size.val = number b (p+32) 8 := by
  have lt := (List.getElem?_eq_some_iff.mp get).1
  have fits := headers.sections.fits
  have room : number (bytes d.val) 40 8 + j*64 + 64 ≤ d.val.length := by omega
  rw [headers.count,(directory reg).2] at lt
  simp only [regular,Bool.and_eq_true] at reg
  have good := List.all_eq_true.mp reg.2 j (List.mem_range.mpr lt)
  rw [Nat.mul_comm 64 j] at good
  have row := headers.sections.row j x get
  exact ⟨⟨_,_,good⟩,row.kind.trans (cell room (by decide)),row.start.trans (cell room (by decide)),
    row.size.trans (cell room (by decide))⟩

private theorem limits (reg : regular (bytes d.val) = true) (headers : HeadersOf d hs) :
    OneExtra hs.sections.val ∧ ∀ x ∈ hs.sections.val,
      x.sh_type.val = 2 ∨ x.sh_type.val = 18 → x.sh_size.val ≤ d.val.length := by
  have no {j : Nat} {x : Shdr} (get : hs.sections.val[j]? = some x) (ext : x.sh_type.val = 18) : False := by
    obtain ⟨⟨_,_,good⟩,kind,_⟩ := rawSection reg headers get
    rw [kind] at ext
    simp [smallSection,ext] at good
  constructor
  · intro i j x y get _ ext _
    exact (no get ext).elim
  intro x mem k
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨⟨_,_,good⟩,kind,_,size⟩ := rawSection reg headers get
  rw [kind] at k
  have other : number (bytes d.val) (number (bytes d.val) 40 8 + j*64+4) 4 ≠ 8 := by omega
  simp only [smallSection,Bool.and_eq_true,beq_eq_false_iff_ne.mpr other,Bool.false_or,
    decide_eq_true_eq,bytes_size] at good
  have := good.1.2
  omega

variable {σ : Type} [bald_input_parse.Foreign σ]

/-- Even slot zero and rows with equal names have their own checked byte. -/
theorem bounded {scan t} {a : bald_input_types.ObjectFile (σ := σ)}
    (reg : regular (bytes d.val) = true) (ob : ObjectOf d hs scan t a) :
    ∀ s ∈ a.symbols.val, Bounded (s.st_info.val / 16) (s.st_info.val % 16) := by
  rw [ob.symbols]
  cases table : scan.symtab with
  | none => simp [(ob.tables.none_ table).1]
  | some j =>
    obtain ⟨_,x,get,kind⟩ := ob.seen.table j table
    obtain ⟨y,at_,_,⟨raw,size,rows,moved⟩,_⟩ := ob.tables.some_ j table
    cases get.symm.trans at_
    have lt := (List.getElem?_eq_some_iff.mp get).1
    have orig : j.val < hs.sections.val.length := by rw [ob.repaired.length_eq]; exact lt
    have repair := (List.forall₂_iff_get.mp ob.repaired).2 j.val orig lt
    simp only [List.get_eq_getElem,(List.getElem?_eq_some_iff.mp get).2] at repair
    obtain ⟨_,k,_,offset,len,_⟩ := same_kind repair
    obtain ⟨⟨_,_,good⟩,k',offset',len'⟩ := rawSection reg ob.headers (List.getElem?_eq_getElem orig)
    rw [k,k'] at kind
    rw [len,len'] at size
    rw [offset,offset'] at rows
    rw [moved]
    intro s mem
    obtain ⟨r,in_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp in_
    have inside := (List.getElem?_eq_some_iff.mp slot).1
    have info := (rows.row i r slot).info
    have fits := rows.fits
    rw [cell (by omega) (by decide),byte,Nat.mul_comm i 24] at info
    have eq : (common r).st_info = r.st_info := by unfold common; split <;> rfl
    rw [eq,info]
    exact DriverDomainSymbolKinds.checked (i := i) good kind (by omega)

variable [bald_input_parse.Calls σ]

theorem object_bounded (layouts : Layouts σ) {par storage options} {nm : Str} {a}
    (gnu : options.lld = false) (reg : regular (bytes d.val) = true)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) :
    ∀ s ∈ a.symbols.val, Bounded (s.st_info.val / 16) (s.st_info.val % 16) := by
  obtain ⟨_,_,_,ob,_⟩ := object_ok layouts gnu (directory reg).1 (fun _ => limits reg) run
  exact bounded reg ob

#print axioms object_bounded
end LinkReference.Equivalence.DriverProductionFeatures
