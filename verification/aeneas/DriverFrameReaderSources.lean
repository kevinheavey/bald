import DriverFrameChoiceSources

/-! Strengthen the origin argument in DriverFrameChoice.directory. Keep the
actual file bytes alongside the section array, before projecting names. -/
namespace DriverFrameReader
open SystemLink SystemLink.Meaning LinkReference LinkReference.Equivalence DriverGnuDomain
open Relr.Elf (number bytes Format)
open CoreLink (letters)

attribute [local irreducible] number bytes Short.num Short.byte Short.text

private theorem large {b : ByteArray} (h : regular b = true) : 64 < b.size := by
  simp only [regular, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨_,_,_,_,_,_,_,_,lo,hi,index,_⟩ := h
  omega

theorem source {disk : CoreLink.Files} {args : List String} {p : Selection}
    (asks : AsksSystemFor inv disk args p)
    (direct : ∀ file ∈ p.link.source.files, Direct disk file.path ∧ disk.read file.path = some file.bytes) :
    ∀ file ∈ p.link.source.files, regular file.bytes = true ∧
      ∃ path o, ObjectFile.read path file.bytes = .ok o ∧ file.sections = o.sections := by
  obtain ⟨_,opened,run,covers,_⟩ := asks
  unfold System.program at run
  obtain ⟨⟨_,_,_⟩,again,run⟩ := System.snap_ok.mp run
  cases opened.symm.trans again
  obtain ⟨own,_,run⟩ := CoreLink.bind_ok.mp (System.lift_ok.mp run)
  obtain ⟨⟨fate,index⟩,settled,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨⟨last,atoms⟩,trim,run⟩ := CoreLink.bind_ok.mp run
  cases run
  obtain ⟨_,_,t⟩ := trim_exact trim
  simp only [Covers, Bool.and_eq_true, beq_iff_eq] at covers
  have machine : own.machine = .x86 := by
    rw [← covers.1,t.options]
    exact (settled_options settled).1.symm
  have come := settleNames_come machine settled
  rw [← t.files] at come
  obtain ⟨r,_,inputs⟩ := System.opened_inputs opened
  intro file mem
  obtain ⟨d,diskRead⟩ := direct file mem
  obtain ⟨_,_,fromDisk,reg⟩ := d.read
  cases fromDisk.symm.trans diskRead
  refine ⟨reg,?_⟩
  have big := large reg
  rcases come file mem with ⟨empty,_⟩ | ⟨g,m,x86,h,tidy,like⟩
  · omega
  cases (show g = h from Except.ok.inj ((Short.tidy_x86 x86).symm.trans tidy))
  rw [like.bytes] at big reg
  rcases inputs g m with ⟨path,hide,b,_,edit⟩ | ⟨mach,text,pkg⟩
  · obtain ⟨bytes,o,_,read,rfl⟩ := System.Opened.edited edit
    obtain ⟨_,seen⟩ := ObjectFile.read_reads read
    unfold Finish.slim at big reg like
    split at big
    · simp only [ByteArray.size_extract] at big
      omega
    · rename_i full
      rw [ite_eq_right full] at reg like
      have original : file.bytes = bytes := by
        rw [like.bytes]
        unfold Finish.bound Resolved.plain
        split <;> split <;> exact seen.bytes
      have same : file.sections = o.sections := by
        unfold Finish.bound Resolved.plain at like
        split at like <;> split at like <;> exact like.sections
      rw [original]
      exact ⟨_,_,read,same⟩
  · simp only [System.package, Input.objects, List.mem_singleton] at pkg
    rw [pkg] at big
    exact (Nat.not_lt_zero 64 big).elim

def pos (b : ByteArray) (i : Nat) := number b 40 8 + 64*i
def names (b : ByteArray) := number b (pos b (number b 62 2)+24) 8
def limit (b : ByteArray) := number b (pos b (number b 62 2)+32) 8
def offset (b : ByteArray) (i : Nat) := number b (pos b i) 4
def kind (b : ByteArray) (i : Nat) := number b (pos b i+4) 4

/-- Unlike the whole-file reference scan, c_str stops at the table boundary. -/
def scan (b : ByteArray) (i : Nat) :=
  Short.textIn b (limit b - offset b i) (names b + offset b i)

private theorem bounded {b : ByteArray} {p n m k : Nat}
    (zero : Short.byte b (p+k) = 0) (left : k < n) (right : k < m) :
    Short.textIn b n p = Short.textIn b m p := by
  induction k generalizing n m p with
  | zero =>
    rw [Nat.add_zero] at zero
    cases n <;> cases m <;> first | omega | simp [Short.textIn,zero]
  | succ k ih =>
    cases n <;> cases m <;> try omega
    rename_i n m
    simp only [Short.textIn]
    rw [ih (p := p+1) (n := n) (m := m) (by rw [show p+1+k = p+k.succ by omega]; exact zero)
      (by omega) (by omega)]

private theorem stop {b : ByteArray} {start size p : Nat}
    (small : smallSection b start size p = true) (nz : number b (p+4) 4 ≠ 0) :
    ∃ k, number b p 4 + k < size ∧ Short.byte b (start + number b p 4 + k) = 0 := by
  have take (s : String)
      (test : (number b p 4 + s.length < size &&
        bytes b (start + number b p 4 + s.length) == 0 &&
        s.toList.zipIdx.all fun (c,i) => bytes b (start + number b p 4 + i) == c.toNat) = true) :
      ∃ k, number b p 4 + k < size ∧ Short.byte b (start + number b p 4 + k) = 0 := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Short.byte_eq] at test
    exact ⟨_,test.1⟩
  simp only [smallSection, Bool.and_eq_true] at small
  replace small := small.2
  split at small <;> try simp only [Bool.and_eq_true, Bool.or_eq_true] at small
  · contradiction
  · rcases small with ((h | h) | h)
    · exact take ".text" h.2
    · exact take ".data" h.2
    · exact take ".rodata" h.2
  · exact take ".bss" small.2
  · rcases small.2 with h | h
    · exact take ".strtab" h
    · exact take ".shstrtab" h
  · exact take ".symtab" small.1.1.1.1.2
  · exact take ".rela.text" small.1.1.1.1.2
  · contradiction

structure Coordinates (file : ObjectFile) : Prop where
  count : file.sections.size = number file.bytes 60 2
  few : file.sections.size ≤ 64
  small : file.bytes.size ≤ 1048576
  headers : pos file.bytes file.sections.size ≤ file.bytes.size
  strings : names file.bytes + limit file.bytes ≤ file.bytes.size
  rows : ∀ i < file.sections.size, let s := file.sections[i]!
    s.index = i ∧ s.kind = kind file.bytes i ∧
      (s.kind ≠ 0 → offset file.bytes i < limit file.bytes ∧ scan file.bytes i = letters s.name)

theorem coordinates {file : ObjectFile} (reg : regular file.bytes = true)
    {path o} (read : ObjectFile.read path file.bytes = .ok o) (eq : file.sections = o.sections) :
    Coordinates file := by
  generalize hb : file.bytes = b at reg read
  obtain ⟨_,seen⟩ := ObjectFile.read_reads read
  have machine : Machine.ofFile b = some .x86 := by
    simp only [regular, DriverGnuDomain.header, Bool.and_eq_true, beq_iff_eq, and_assoc] at reg
    obtain ⟨_,_,_,_,width,endian,_,_,_,code,_⟩ := reg
    have fmt : Format.of b = {} := by
      unfold Format.of
      rw [width,endian]
      rfl
    unfold Machine.ofFile
    rw [fmt]
    dsimp only
    rw [show Format.number {} b 18 2 = 62 from code]
    rfl
  have x86 := Option.some.inj (seen.machine.symm.trans machine)
  have ok := label_ok read
  cases decode : ObjectFile.decode b with
  | error => rw [decode] at ok; cases ok
  | ok f =>
  rw [decode] at ok
  cases Except.ok.inj ok
  obtain ⟨info,d⟩ := Short.decoded decode x86
  simp only [regular, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at reg
  obtain ⟨_,small,few,_,_,_,_,_,_,fits,index,_,inside,_,_,each⟩ := reg
  have count : number b 60 2 ≠ 0 := by omega
  have simple : number b 62 2 ≠ 0xffff := by omega
  have size : f.sections.size = number b 60 2 := by
    rw [d.sections.1,d.tables.sections,Array.size_map,Array.size_range]
    simp only [Short.readSections, ← Short.num_eq, count, ↓reduceIte, Array.size_map, Array.size_range]
  constructor <;> simp only [hb,eq]
  · exact size
  · omega
  · exact small
  · rw [size]; exact fits
  · exact inside
  intro i lt
  obtain ⟨s,atRow,same⟩ := d.sections.2 i (d.sections.1 ▸ lt)
  rw [size] at lt
  simp only [Short.readSections, ← Short.num_eq, count, simple, ↓reduceIte] at atRow
  rw [Array.getElem?_map, Array.getElem?_range, ite_eq_left lt, Option.map_some] at atRow
  cases atRow
  have label := same.name
  have ty := same.kind
  simp only [Short.readSection, ← Short.num_eq] at label ty
  refine ⟨same.index,ty,?_⟩
  intro nz
  obtain ⟨k,room,zero⟩ := stop (List.all_eq_true.mp each i (List.mem_range.mpr lt))
    (ty ▸ nz)
  unfold scan limit names offset pos
  refine ⟨by omega,?_⟩
  rw [label]
  unfold Short.text
  exact bounded zero (by omega) (by omega)

#print axioms source
#print axioms coordinates
end DriverFrameReader
