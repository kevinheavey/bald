import HeaderStage
import LinkFinishRead

/-! The reference can read the sections of the written file, so it finds the
note for the build ID there. -/
open Aeneas Aeneas.Std Result
namespace HeaderImage
open HeaderRows HeaderBytes HeaderRead HeaderStage
open BaldStage hiding Sound Table
set_option linter.unusedSimpArgs false
abbrev Shdr := bald_output_section_headers.bald_elf_abi.Shdr

theorem At.drop {b xs} (h : At b 0 xs) (k : Nat) : At b k (xs.drop k) := by
  intro i x e
  rw [List.getElem?_drop] at e
  simpa using h _ x e

/-- One section header, as the reference reads it. -/
structure Fields (b : ByteArray) (p : Nat) (r : Shdr) : Prop where
  «name» : Relr.Elf.number b p 4 = r.sh_name.val
  kind : Relr.Elf.number b (p+4) 4 = r.sh_type.val
  flags : Relr.Elf.number b (p+8) 8 = r.sh_flags.val
  addr : Relr.Elf.number b (p+16) 8 = r.sh_addr.val
  start : Relr.Elf.number b (p+24) 8 = r.sh_offset.val
  size : Relr.Elf.number b (p+32) 8 = r.sh_size.val
  link : Relr.Elf.number b (p+40) 4 = r.sh_link.val

theorem read_section {b p r} (a : At b p (SectionBytes.shdrBytes r)) : Fields b p r := by
  unfold SectionBytes.shdrBytes at a
  obtain ⟨a,h10⟩ := a.append
  obtain ⟨a,h9⟩ := a.append
  obtain ⟨a,h8⟩ := a.append
  obtain ⟨a,h7⟩ := a.append
  obtain ⟨a,h6⟩ := a.append
  obtain ⟨a,h5⟩ := a.append
  obtain ⟨a,h4⟩ := a.append
  obtain ⟨a,h3⟩ := a.append
  obtain ⟨h1,h2⟩ := a.append
  simp only [List.length_append,FileParts.little_length] at h2 h3 h4 h5 h6 h7
  have w4 (x : Std.U32) : x.val < 256 ^ 4 := by scalar_tac
  have w8 (x : Std.U64) : x.val < 256 ^ 8 := by scalar_tac
  exact ⟨h1.number (w4 _),h2.number (w4 _),h3.number (w8 _),h4.number (w8 _),h5.number (w8 _),h6.number (w8 _),h7.number (w4 _)⟩

theorem format {b : ByteArray} {l shoff shnum h} (good : Header l shoff shnum h) (a : At b 0 h.e_ident.val) :
    Relr.Elf.Format.of b = ⟨8,false⟩ ∧
      (List.range 6).all (fun i => Relr.Elf.bytes b i == (((⟨8,false⟩ : Relr.Elf.Format).ident[i]?).getD 0).toNat) = true := by
  rw [good.ident] at a
  have g (i : Nat) (x : Std.U8) (e : ([0x7f#u8,0x45#u8,0x4c#u8,0x46#u8,2#u8,1#u8,1#u8,l.osabi,l.abi_version] ++ List.replicate 7 0#u8)[i]? = some x) :
      Relr.Elf.bytes b i = x.val := by simpa using a i x e
  constructor
  · unfold Relr.Elf.Format.of
    rw [g 4 _ rfl,g 5 _ rfl]
    rfl
  · simp only [List.range_succ,List.range_zero,List.nil_append,List.cons_append,List.all_cons,List.all_nil,
      g 0 _ rfl,g 1 _ rfl,g 2 _ rfl,g 3 _ rfl,g 4 _ rfl,g 5 _ rfl]
    rfl

/-! The fields of an x86-64 file. -/

theorem sections_eq (b : ByteArray) : (⟨8,false⟩ : Relr.Elf.Format).sections b = Relr.Elf.number b 40 8 := by
  simp [Relr.Elf.Format.sections,Relr.Elf.Format.address,Relr.Elf.Format.number,Relr.Elf.Format.tableField]

theorem names_eq (b : ByteArray) : (⟨8,false⟩ : Relr.Elf.Format).sectionNames b =
    if Relr.Elf.number b 62 2 = 0xffff then Relr.Elf.number b (Relr.Elf.number b 40 8 + 40) 4 else Relr.Elf.number b 62 2 := by
  simp [Relr.Elf.Format.sectionNames,sections_eq,Relr.Elf.Format.number,Relr.Elf.Format.header,Nat.add_assoc]

theorem count_eq (b : ByteArray) : (⟨8,false⟩ : Relr.Elf.Format).sectionCount b =
    if Relr.Elf.number b 60 2 = 0 ∧ Relr.Elf.number b 40 8 ≠ 0 then Relr.Elf.number b (Relr.Elf.number b 40 8 + 32) 8 else Relr.Elf.number b 60 2 := by
  simp [Relr.Elf.Format.sectionCount,sections_eq,Relr.Elf.Format.number,Relr.Elf.Format.header,Relr.Elf.Format.address,Nat.add_assoc]

theorem section_eq (b : ByteArray) (i p : Nat) : ((⟨8,false⟩ : Relr.Elf.Format).readSection b i p).kind = Relr.Elf.number b (p+4) 4 ∧
    ((⟨8,false⟩ : Relr.Elf.Format).readSection b i p).flags = Relr.Elf.number b (p+8) 8 ∧
    ((⟨8,false⟩ : Relr.Elf.Format).readSection b i p).start = Relr.Elf.number b (p+24) 8 ∧
    ((⟨8,false⟩ : Relr.Elf.Format).readSection b i p).size = Relr.Elf.number b (p+32) 8 := by
  simp [Relr.Elf.Format.readSection,Relr.Elf.Format.number,Relr.Elf.Format.address,Nat.add_assoc]

/-- What the rows of the section headers need from layout. -/
structure Wired (w : Work) (n : Nat) : Prop where
  shoff : w.shoff = w.plan.shoff
  shnum : w.shnum.val = w.tail.order.val.length + SectionRows.one w.plan.symtab_name + SectionRows.one w.plan.strtab_name +
    SectionRows.one w.plan.symtab_shndx + 2
  outputs : ∀ (k : Nat) id o, w.tail.order.val[k]? = some id → w.plan.name_offsets.val[k]? = some o →
    ∃ s, w.tail.outsecs.val[SectionRows.number id]? = some s ∧ SectionNames.NameAt w.plan.shstrtab.val o.val s.«name».val
  tables : ∀ o, w.plan.symtab_name = some o ∨ w.plan.strtab_name = some o ∨ w.plan.symtab_shndx.map (·.name) = some o ∨ w.plan.shstrtab_name = o →
    ∃ s, SectionNames.NameAt w.plan.shstrtab.val o.val s
  /-- Sections with bytes in the file end there. -/
  ends : ∀ id ∈ w.tail.order.val, ∀ s, w.tail.outsecs.val[SectionRows.number id]? = some s →
    (s.sh_type.val ≠ 8 ∨ ∃ x ∈ w.tail.emit_relocs.val, SectionRows.number x.section = SectionRows.number id) → s.offset.val + s.size.val ≤ n

/-- The image, its rows and the place of its strings. -/
structure Rows (w : Work) (b : ByteArray) (rows : List Shdr) : Prop where
  format : Relr.Elf.Format.of b = ⟨8,false⟩
  table : SectionRows.Table w.tail w.plan rows
  directory : Relr.Elf.number b 40 8 = w.plan.shoff.val
  count : (Relr.Elf.Format.of b).sectionCount b = rows.length
  each : ∀ (i : Nat) r, rows[i]? = some r → Fields b (w.plan.shoff.val + 64 * i) r
  strings : (LinkFinish.stringsOf b).start = w.plan.shstrtab_off.val ∧ (LinkFinish.stringsOf b).size = w.plan.shstrtab.val.length
  bytes : At b w.plan.shstrtab_off.val w.plan.shstrtab.val

theorem small {w : Work} {rows} (t : SectionRows.Table w.tail w.plan rows) (few : w.tail.order.val.length < 2 ^ 31) :
    2 ≤ rows.length ∧ rows.length < 2 ^ 32 := by
  have := SectionBytes.counted t
  have one_ {α} (o : Option α) : SectionRows.one o ≤ 1 := by unfold SectionRows.one; split <;> omega
  have := one_ w.plan.symtab_name; have := one_ w.plan.strtab_name; have := one_ w.plan.symtab_shndx
  omega

theorem rows_of {w : Work} {s a n} {old new : Slice Std.U8} (left : Left w s a old.val new.val) (ends : Ends w n) (wired : Wired w n)
    (low : 64 ≤ w.plan.shoff.val) : ∃ rows, Rows w (bytesOf new) rows := by
  obtain ⟨h,_,rest,vn,good,_,_,_⟩ := left.front
  obtain ⟨rows,table_,back⟩ := left.back
  have all : At (bytesOf new) 0 new.val := At.of new
  have tail_ := At.drop all w.plan.shstrtab_off.val
  rw [back] at tail_
  obtain ⟨tail_,headers_⟩ := tail_.append
  obtain ⟨strings_,_⟩ := tail_.append
  have apart := ends.apart
  rw [List.length_append,List.length_replicate,show w.plan.shstrtab_off.val + (w.plan.shstrtab.val.length +
    (w.plan.shoff.val - w.plan.shstrtab_off.val - w.plan.shstrtab.val.length)) = w.plan.shoff.val by omega] at headers_
  rw [vn] at all
  obtain ⟨ident_,r⟩ := read_header all.append.1.append.1
  obtain ⟨fmt,_⟩ := format good ident_
  have each (i : Nat) (r) (e : rows[i]? = some r) : Fields (bytesOf new) (w.plan.shoff.val + 64 * i) r :=
    read_section (headers_.row SectionBytes.shdr_length i r e)
  have counted_ := SectionBytes.counted table_
  have n_ : w.shnum.val = rows.length := by rw [wired.shnum,counted_]
  obtain ⟨two,top⟩ := small table_ ends.few
  have dir : Relr.Elf.number (bytesOf new) 40 8 = w.plan.shoff.val := by rw [r.shoff,good.place,wired.shoff]
  obtain ⟨first,outs,side,last,is,zero,size0,link0,_,_,_,_,kind_,flags_,name_,start_,size_⟩ := table_.parts
  have row0 := each 0 first (by rw [is]; rfl)
  rw [Nat.mul_zero,Nat.add_zero] at row0
  have rowl := each (rows.length - 1) last (by
    have e : rows.length - 1 = (first :: (outs ++ side)).length := by rw [is]; simp; omega
    rw [e,is,← List.cons_append,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl)
  have names_ : (Relr.Elf.Format.of (bytesOf new)).sectionNames (bytesOf new) = rows.length - 1 := by
    rw [fmt,names_eq,r.shstrndx,good.names,n_,dir,row0.link,link0]
    split <;> split <;> omega
  have count_ : (Relr.Elf.Format.of (bytesOf new)).sectionCount (bytesOf new) = rows.length := by
    rw [fmt,count_eq,r.shnum,good.sections,n_,dir,row0.size,size0]
    split <;> split <;> omega
  refine ⟨rows,fmt,table_,dir,count_,each,?_,strings_⟩
  unfold LinkFinish.stringsOf
  simp only [names_]
  rw [fmt,sections_eq,dir]
  have same := section_eq (bytesOf new) 0 (w.plan.shoff.val + 64 * (rows.length - 1))
  rw [rowl.start,rowl.size,start_,size_] at same
  exact ⟨same.2.2.1,same.2.2.2⟩

/-! ## Names -/

theorem get_byte {b : ByteArray} {p : Nat} (h : p < b.size) : (b.get! p).toNat = Relr.Elf.bytes b p := by
  unfold Relr.Elf.bytes
  rw [dite_eq_left h]
  simp [ByteArray.get!,ByteArray.get,Array.getElem!_eq_getD,Array.getD,h]

/-- The string of a name ends at its first zero. -/
theorem ends_at {b : ByteArray} {off o : Nat} {strs s : List Std.U8} (a : At b off strs) (whole : off + strs.length ≤ b.size)
    (n : SectionNames.NameAt strs o s) : ∃ m ≤ s.length, LinkFinish.Ends b (off + o) (off + strs.length) m ∧
      (∀ i < m, ∃ x, s[i]? = some x ∧ x.val ≠ 0) ∧ (m < s.length → ∃ x, s[m]? = some x ∧ x.val = 0) ∧
      (b.extract (off + o) (off + o + m)).data.toList = (s.take m).map (·.val.toUInt8) := by
  obtain ⟨lt,is⟩ := n
  have at_ (i : Nat) (le : i ≤ s.length) : ∃ x, (s ++ [0#u8])[i]? = some x ∧ (b.get! (off + o + i)).toNat = x.val := by
    obtain ⟨x,e⟩ : ∃ x, (s ++ [0#u8])[i]? = some x := ⟨(s ++ [0#u8])[i]'(by rw [List.length_append,List.length_singleton]; omega),List.getElem?_eq_getElem _⟩
    refine ⟨x,e,?_⟩
    rw [← is,List.getElem?_take_of_lt (by omega),List.getElem?_drop] at e
    rw [get_byte (by omega),Nat.add_assoc]
    exact a _ x e
  have some_ : ∃ m, m ≤ s.length ∧ (b.get! (off + o + m)).toNat = 0 := by
    obtain ⟨x,e,v⟩ := at_ s.length (Nat.le_refl _)
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at e
    cases e
    exact ⟨_,Nat.le_refl _,v⟩
  classical
  have first := Nat.find_spec some_
  have before (i : Nat) (h : i < Nat.find some_) : ¬(i ≤ s.length ∧ (b.get! (off + o + i)).toNat = 0) := Nat.find_min some_ h
  refine ⟨Nat.find some_,first.1,⟨by have := first.1; omega,fun i h c => before i h ⟨by have := first.1; omega,by rw [c]; rfl⟩,
    UInt8.toNat_inj.mp first.2⟩,fun i h => ?_,fun h => ?_,?_⟩
  · obtain ⟨x,e,v⟩ := at_ i (by have := first.1; omega)
    rw [List.getElem?_append_left (by have := first.1; omega)] at e
    exact ⟨x,e,fun z => before i h ⟨by have := first.1; omega,v.trans z⟩⟩
  · obtain ⟨x,e,v⟩ := at_ _ first.1
    rw [List.getElem?_append_left h] at e
    exact ⟨x,e,v.symm.trans first.2⟩
  · have le := first.1
    generalize Nat.find some_ = m at le
    refine List.ext_getElem? fun i => ?_
    by_cases inside : i < m
    · obtain ⟨x,e,v⟩ := at_ i (by omega)
      rw [List.getElem?_append_left (by omega)] at e
      rw [List.getElem?_map,List.getElem?_take_of_lt inside,e,Array.getElem?_toList]
      have small : off + o + i < b.data.size := by change _ < b.size; omega
      have is : b.data[off + o + i] = x.val.toUInt8 := by
        apply UInt8.toNat_inj.mp
        have : (b.get! (off + o + i)).toNat = b.data[off + o + i].toNat := by
          have small' : off + o + i < b.size := small
          simp [ByteArray.get!,Array.getElem!_eq_getD,Array.getD,small']
        rw [← this,v]
        have := x.hBounds
        simp only [Nat.toUInt8,UInt8.toNat_ofNat']
        exact (Nat.mod_eq_of_lt (by scalar_tac)).symm
      simp only [ByteArray.data_extract,Array.getElem?_extract]
      rw [ite_eq_left (by omega),Array.getElem?_eq_getElem small,is]
      rfl
    · rw [List.getElem?_eq_none (by simp only [ByteArray.data_extract,Array.length_toList,Array.size_extract]; omega),
        List.getElem?_eq_none (by rw [List.length_map,List.length_take]; omega)]

/-- A row describes an output section, or a table that is not loaded. -/
theorem kind_of {w : Work} {n rows} (t : SectionRows.Table w.tail w.plan rows) (ends : Ends w n) (i : Nat) (r) (e : rows[i]? = some r) :
    (i = 0 ∧ r.sh_type.val = 0 ∧ r.sh_flags.val = 0) ∨
    (∃ j id o, i = j + 1 ∧ w.tail.order.val[j]? = some id ∧ w.plan.name_offsets.val[j]? = some o ∧ SectionRows.OutputRow w.tail id o r) ∨
    (w.tail.order.val.length < i ∧ r.sh_flags.val = 0 ∧ (r.sh_type.val = 2 ∨ r.sh_type.val = 3 ∨ r.sh_type.val = 18) ∧ (some r.sh_name = w.plan.symtab_name ∨
      some r.sh_name = w.plan.strtab_name ∨ some r.sh_name = w.plan.symtab_shndx.map (·.name) ∨ w.plan.shstrtab_name = r.sh_name)) := by
  obtain ⟨first,outs,side,last,is,zero,_,_,len,each,_,sides,kind_,flags_,name_,_⟩ := t.parts
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · rw [is] at e; cases e
    exact .inl ⟨rfl,zero.1,zero.2.1⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp pos)
  rw [is,List.getElem?_cons_succ] at e
  by_cases out : j < outs.length
  · rw [List.append_assoc,List.getElem?_append_left out] at e
    have at1 := List.getElem?_eq_getElem (l := w.tail.order.val) (by omega : j < _)
    have at2 := List.getElem?_eq_getElem (l := w.plan.name_offsets.val) (by rw [ends.named]; omega : j < _)
    exact .inr (.inl ⟨j,_,_,rfl,at1,at2,each j _ _ r at1 at2 e⟩)
  · rw [List.append_assoc,List.getElem?_append_right (by omega)] at e
    have mem := List.mem_of_getElem? e
    refine .inr (.inr ?_)
    rcases List.mem_append.mp mem with m | m
    · have good := sides r m
      refine ⟨by omega,good.flags,good.kind,?_⟩
      rcases good.spelt with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨by omega,flags_,.inr (.inl kind_),.inr (.inr (.inr name_.symm))⟩

/-- The names of all rows but the first are in the table. -/
theorem name_of {w : Work} {n rows} (t : SectionRows.Table w.tail w.plan rows) (ends : Ends w n) (wired : Wired w n) (i : Nat) (r)
    (pos : 0 < i) (e : rows[i]? = some r) : ∃ s, SectionNames.NameAt w.plan.shstrtab.val r.sh_name.val s := by
  rcases kind_of t ends i r e with ⟨rfl,_⟩ | ⟨j,_,_,_,at1,at2,row⟩ | ⟨_,_,_,h⟩
  · exact absurd pos (Nat.lt_irrefl _)
  · rw [row.spelt]
    obtain ⟨s,_,h⟩ := wired.outputs j _ _ at1 at2
    exact ⟨_,h⟩
  · rcases h with h | h | h | h
    · exact wired.tables _ (.inl h.symm)
    · exact wired.tables _ (.inr (.inl h.symm))
    · exact wired.tables _ (.inr (.inr (.inl h.symm)))
    · exact wired.tables _ (.inr (.inr (.inr h)))

/-! ## Reading the image -/

theorem program_eq (b : ByteArray) (p : Nat) : ((⟨8,false⟩ : Relr.Elf.Format).readProgram b p).offset = Relr.Elf.number b (p+8) 8 ∧
    ((⟨8,false⟩ : Relr.Elf.Format).readProgram b p).filesz = Relr.Elf.number b (p+32) 8 := by
  simp [Relr.Elf.Format.readProgram,Relr.Elf.Format.number,Relr.Elf.Format.address]

theorem programs_eq (b : ByteArray) : (⟨8,false⟩ : Relr.Elf.Format).programs b = (Relr.Elf.number b 32 8,Relr.Elf.number b 56 2) := by
  simp [Relr.Elf.Format.programs,Relr.Elf.Format.number,Relr.Elf.Format.address,Relr.Elf.Format.header]

/-- The row that the stage reads for a section header. -/
theorem row_eq {w : Work} {b rows} (R : Rows w b rows) {i : Nat} {r} (e : rows[i]? = some r) (nm : LinkEdit.Name) :
    (LinkFinish.rowOf b i nm).kind = r.sh_type.val ∧ (LinkFinish.rowOf b i nm).flags = r.sh_flags.val ∧
    (LinkFinish.rowOf b i nm).start = r.sh_offset.val ∧ (LinkFinish.rowOf b i nm).size = r.sh_size.val ∧
    LinkFinish.nameOf b i = w.plan.shstrtab_off.val + r.sh_name.val := by
  have f := R.each i r e
  have place_ : (Relr.Elf.Format.of b).sections b + (Relr.Elf.Format.of b).section_ * i = w.plan.shoff.val + 64 * i := by
    rw [R.format,sections_eq,R.directory]; rfl
  have same := section_eq b i (w.plan.shoff.val + 64 * i)
  rw [f.kind,f.flags,f.start,f.size] at same
  unfold LinkFinish.rowOf LinkFinish.nameOf
  simp only [place_]
  rw [R.strings.1,R.format]
  exact ⟨same.1,same.2.1,same.2.2.1,same.2.2.2,by rw [Relr.Elf.Format.number_little _ _ _ _ rfl,f.name]⟩

/-- Every program header of the layout ends inside the file. -/
def Within (w : Work) (n : Nat) : Prop := ∀ v, bald_output_program_headers.program_headers w.layout = ok (.Ok v) →
  ∀ r ∈ v.val, r.p_offset.val + r.p_filesz.val ≤ n

/-- What the rows describe, as far as stage 85 does not say it: the segments and sections in its statement are not repeated here. -/
structure Rowed (l : Layout) (a : Addresses) (n : Nat) : Prop where
  outputs : ∀ (k : Nat) (x : HeaderRows.Section), l.outsecs.val[k]? = some x → ∃ o, a.outputs[k]? = some o ∧
    o.offset.val = x.offset.val ∧ o.size.val = x.size.val ∧ o.sh_type.val = x.sh_type.val ∧ o.flags.val = x.flags.val
  stored : ∀ (id : Std.U32) x, l.gnu_property_sec = some id ∨ l.eh_hdr_sec = some id ∨ l.sframe_sec = some id →
    l.outsecs.val[id.val]? = some x → x.sh_type.val ≠ 8 ∧ x.flags.val &&& 2 ≠ 0 ∧ 0 < x.size.val
  /-- Only loaded sections can ask for the memory of a node. -/
  nodes : ∀ x ∈ l.outsecs.val, bound l.paged x → x.flags.val &&& 2 ≠ 0
  notes : ∀ x ∈ l.note_segments.val, x.offset.val + x.size.val ≤ n
  tls : ∀ t, l.tls = some t → t.offset.val + t.filesz.val ≤ n
  relro : ∀ r, l.relro = some r → Alone l r ∧
    (∃ s ∈ l.segments.val, s.vaddr.val ≤ r.addr.val ∧ r.addr.val < s.vaddr.val + s.memsz.val) ∧
    ∀ s ∈ l.segments.val, s.vaddr.val ≤ r.addr.val → r.addr.val < s.vaddr.val + s.memsz.val →
      s.filesz.val ≠ 0 ∧ r.offset.val + s.vaddr.val = s.offset.val + r.addr.val ∧ r.addr.val ≤ s.vaddr.val + s.filesz.val

/-- The last byte of a loaded section lies before the end of the loaded part. -/
theorem Rowed.ends {l : Layout} {a n} (r : Rowed l a n) (files : ∀ k i, Zone a k i → a.headers ≤ i ∧ i < a.finish ∧ ∀ m, m ≠ k → ¬Zone a m i)
    {k : Nat} {x : HeaderRows.Section} (there : l.outsecs.val[k]? = some x) (bits : x.sh_type.val ≠ 8) (loaded : x.flags.val &&& 2 ≠ 0)
    (some_ : 0 < x.size.val) : x.offset.val + x.size.val ≤ a.finish := by
  obtain ⟨o,out,eo,es,et,ef⟩ := r.outputs k x there
  have := (files k (x.offset.val + x.size.val - 1) ⟨o,out,by rw [et]; exact bits,by rw [ef]; exact loaded,by omega,by omega⟩).2.1
  omega

theorem fits {w : Work} {s a n} (set : Settled w s a n) (r : Rowed w.layout a n)
    (extent : ∀ h ∈ a.loads, h.segment.offset + h.segment.filesz ≤ a.finish) : Fits w.layout n where
  table := Nat.le_trans set.described.headers (Nat.le_trans set.sorted.1 set.sorted.2.2)
  sections := fun id x named there => by
    obtain ⟨bits,loaded,some_⟩ := r.stored id x named there
    exact Nat.le_trans (r.ends set.files there bits loaded some_) (Nat.le_trans set.sorted.2.1 set.sorted.2.2)
  nodes := fun x mem asks bits => by
    have loaded := r.nodes x mem asks
    obtain ⟨k,lt,rfl⟩ := List.getElem_of_mem mem
    have size : 0 < (w.layout.outsecs.val[k]).size.val := by
      simp only [bound,Bool.and_eq_true,bne_iff_ne] at asks
      exact Nat.pos_of_ne_zero fun z => asks.2 (UScalar.eq_of_val_eq z)
    exact Nat.le_trans (r.ends set.files (List.getElem?_eq_getElem lt) bits loaded size) (Nat.le_trans set.sorted.2.1 set.sorted.2.2)
  notes := r.notes
  tls := r.tls
  relro := fun q some_ => by
    obtain ⟨alone,held,all⟩ := r.relro q some_
    refine ⟨alone,held,fun s mem low high => ?_⟩
    obtain ⟨bytes,place,stored⟩ := all s mem low high
    have := extent (a.program (segment s)) (List.mem_map_of_mem (by rw [set.described.segments]; exact List.mem_map_of_mem mem))
    have start : a.start (segment s) = s.offset.val := by rw [same_start set.described,ite_eq_left bytes]
    change a.start (segment s) + s.filesz.val ≤ a.finish at this
    rw [start] at this
    exact ⟨place,stored,Nat.le_trans this (Nat.le_trans set.sorted.2.1 set.sorted.2.2)⟩

theorem within {w : Work} {s a n} (set : Settled w s a n) (fits : Fits w.layout n) (extent : ∀ h ∈ a.loads, h.segment.offset + h.segment.filesz ≤ a.finish) :
    Within w n := by
  intro v made
  obtain ⟨rows,run,table_,_⟩ := HeaderRows.headers set.described.static (by have := set.described.few; omega) set.described.planned
  obtain rfl : v = rows := by simpa using made.symm.trans run
  exact inside set.described table_ fits fun h mem => Nat.le_trans (extent h mem) (Nat.le_trans set.sorted.2.1 set.sorted.2.2)

theorem readable {w : Work} {s a n} {old new : Slice Std.U8} (set : Settled w s a n) (size : old.val.length = n) (left : Left w s a old.val new.val)
    (ends : Ends w n) (wired : Wired w n) (within : Within w n) {rows} (R : Rows w (bytesOf new) rows) : LinkFinish.Readable (bytesOf new) := by
  obtain ⟨h,hs,rest,vn,good,table_,many,made,run,is⟩ := left.front
  have all : At (bytesOf new) 0 new.val := At.of new
  rw [vn] at all
  obtain ⟨start_,progs⟩ := all.append.1.append
  rw [ehdr_length,Nat.zero_add] at progs
  obtain ⟨ident_,r⟩ := read_header start_
  obtain ⟨fmt,magic_⟩ := format good ident_
  have total : (bytesOf new).size = n := by rw [size_of,left.size,size]
  obtain ⟨low1,low2,low3⟩ := set.sorted
  have top := set.described.headers
  have shoff := ends.start
  have shoff' := ends.apart
  have finish := ends.finish
  have counted_ := SectionBytes.counted R.table
  have few := (small R.table ends.few).1
  have shift : w.plan.shoff.val + 64 * rows.length = n := by rw [counted_]; exact finish
  have get_ (i : Nat) (lt : i < rows.length) : rows[i]? = some rows[i] := List.getElem?_eq_getElem lt
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [fmt]
    refine ⟨by change 64 ≤ (bytesOf new).size; omega,magic_,?_,?_⟩
    · exact r.phentsize.trans good.phentsize
    · exact r.shentsize.trans good.shentsize
  · rw [R.count,fmt,sections_eq,R.directory,total]
    exact ⟨by omega,by change 64 ≤ _; omega,by change _ + 64 * _ ≤ n; omega⟩
  · rw [R.strings.1,R.strings.2,total]; omega
  · intro i pos lt
    rw [R.count] at lt
    obtain ⟨s',name_⟩ := name_of R.table ends wired i _ pos (get_ i lt)
    obtain ⟨m,_,e,_,_,_⟩ := ends_at R.bytes (by rw [total]; omega) name_
    rw [(row_eq R (get_ i lt) .empty).2.2.2.2,R.strings.1,R.strings.2]
    exact ⟨m,e⟩
  · rw [fmt,programs_eq,r.phoff,r.phnum,good.phoff,good.phnum]
    refine ⟨by change 64 + 56 * _ ≤ _; omega,?_⟩
    intro p mem
    unfold LinkFinish.programs at mem
    rw [fmt,programs_eq,r.phoff,r.phnum,good.phoff,good.phnum] at mem
    obtain ⟨i,lt,rfl⟩ := List.mem_map.mp mem
    have lt : i < hs.length := by rw [many]; exact List.mem_range.mp lt
    have e := List.getElem?_eq_getElem lt
    have here := read_row (progs.row phdr_length i _ e)
    have same := program_eq (bytesOf new) (64 + 56 * i)
    have o : Relr.Elf.number (bytesOf new) (64 + 56 * i + 8) 8 = hs[i].p_offset.val := by
      have := congrArg (fun p : LinkReference.Program => p.segment.offset) here
      simpa [Relr.Elf.header,program,Nat.add_assoc] using this
    have z : Relr.Elf.number (bytesOf new) (64 + 56 * i + 32) 8 = hs[i].p_filesz.val := by
      have := congrArg (fun p : LinkReference.Program => p.segment.filesz) here
      simpa [Relr.Elf.header,program,Nat.add_assoc] using this
    rw [o,z] at same
    have stride : (⟨8,false⟩ : Relr.Elf.Format).program = 56 := by simp [Relr.Elf.Format.program]
    unfold LinkFinish.readProgram
    simp only [fmt,programs_eq,r.phoff,good.phoff,stride]
    rw [same.1,same.2,total]
    exact within made run _ (by rw [is]; exact List.getElem_mem lt)
  · intro i lt laid
    rw [R.count] at lt
    have row := row_eq R (get_ i lt) .empty
    unfold LinkFinish.fileEnd
    rw [row.1,row.2.2.1,row.2.2.2.1,total]
    split
    · omega
    next stored =>
    have stored : rows[i].sh_type.val ≠ 8 := by simpa using stored
    unfold LinkFinish.Row.laid LinkFinish.Row.allocated at laid
    rw [row.1,row.2.1] at laid
    rcases kind_of R.table ends i _ (get_ i lt) with ⟨_,k,f⟩ | ⟨j,id,_,_,at1,_,row⟩ | ⟨_,f,k,_⟩
    · simp [k,f] at laid
    · obtain ⟨x,there,o,z,_,k⟩ := row.place
      rw [o,z]
      exact wired.ends id (List.mem_of_getElem? at1) x there (k.imp (fun (k : _ ∧ _) => by rw [← k.1]; exact stored) (fun k => k))
    · rcases k with k | k | k <;> simp [k,f] at laid

/-- One loaded section has the name of the note for a build ID. -/
structure Labelled (w : Work) (a : Addresses) : Prop where
  distinct : (w.tail.order.val.map SectionRows.number).Nodup
  /-- The note is in the section headers, with the bytes that the notes fill. -/
  listed : ∀ v, w.notes.build_id = some v → ∃ id ∈ w.tail.order.val, ∃ x o, SectionRows.number id = NoteBytes.number v.section ∧
    w.tail.outsecs.val[SectionRows.number id]? = some x ∧ a.outputs[NoteBytes.number v.section]? = some o ∧
    x.offset.val = o.offset.val ∧ x.size.val = o.size.val ∧ x.sh_type.val = 7 ∧ x.flags.val &&& 2 ≠ 0 ∧
    x.«name».val.map (·.val.toUInt8) = ".note.gnu.build-id".toUTF8.data.toList ∧
    ∀ y ∈ w.tail.emit_relocs.val, SectionRows.number y.section ≠ SectionRows.number id
  /-- No other section that is loaded has this name. Bald drops the build IDs of inputs. -/
  alone : ∀ v, w.notes.build_id = some v → ∀ id ∈ w.tail.order.val, ∀ x, w.tail.outsecs.val[SectionRows.number id]? = some x →
    x.flags.val &&& 2 ≠ 0 → ∀ m, (∀ i < m, ∃ y, x.«name».val[i]? = some y ∧ y.val ≠ 0) →
      (x.«name».val.take m).map (·.val.toUInt8) = ".note.gnu.build-id".toUTF8.data.toList →
      SectionRows.number id = NoteBytes.number v.section

/-- The reference finds the build ID behind the header of the note. -/
theorem identified {w : Work} {s a n} {old new : Slice Std.U8} (set : Settled w s a n) (size : old.val.length = n) (left : Left w s a old.val new.val)
    (ends : Ends w n) (wired : Wired w n) (within : Within w n) (label : Labelled w a)
    (blank : Blank s a (bytesOf old)) (v) (some_ : w.notes.build_id = some v) :
    ∃ x o, LinkFinish.Image.read (bytesOf new) = .ok x ∧ a.outputs[NoteBytes.number v.section]? = some o ∧
      x.identity = some (o.offset.val + 16,v.value.val) := by
  have low : 64 ≤ w.plan.shoff.val := by
    have := set.described.headers; have := set.sorted.1; have := ends.start; have := ends.apart; omega
  obtain ⟨rows,R⟩ := rows_of left ends wired low
  obtain ⟨x,read,file,_,count_,each⟩ := (readable set size left ends wired within R).read
  rw [R.count] at count_ each
  have total : (bytesOf new).size = n := by rw [size_of,left.size,size]
  have counted_ := SectionBytes.counted R.table
  obtain ⟨id,mem,y,o,same,there,out,eo,es,ek,ef,label_,plain⟩ := label.listed v some_
  obtain ⟨j,jlt,rfl⟩ := List.getElem_of_mem mem
  -- What the reference reads for the output section at this place.
  have find (j : Nat) (jlt : j < w.tail.order.val.length) (y) (there : w.tail.outsecs.val[SectionRows.number w.tail.order.val[j]]? = some y) :
      ∃ r nm m, rows[j+1]? = some r ∧ x.rows[j+1]? = some (LinkFinish.rowOf (bytesOf new) (j+1) nm) ∧ SectionRows.OutputRow w.tail w.tail.order.val[j] r.sh_name r ∧
        nm.data.toList = (y.«name».val.take m).map (·.val.toUInt8) ∧ (∀ i < m, ∃ x, y.«name».val[i]? = some x ∧ x.val ≠ 0) ∧
        m ≤ y.«name».val.length ∧ (m < y.«name».val.length → ∃ x, y.«name».val[m]? = some x ∧ x.val = 0) := by
    have lt : j + 1 < rows.length := by omega
    have e := List.getElem?_eq_getElem lt
    rcases kind_of R.table ends _ _ e with ⟨z,_⟩ | ⟨j',id',off,eq,at1,at2,row⟩ | ⟨far,_⟩
    · omega
    · obtain rfl : j = j' := by omega
      rw [List.getElem?_eq_getElem jlt] at at1; cases at1
      obtain ⟨y',there',name_⟩ := wired.outputs j _ _ (List.getElem?_eq_getElem jlt) at2
      rw [there] at there'; cases there'
      obtain ⟨m,le,en,letters,stop,text⟩ := ends_at R.bytes (by rw [total]; have := ends.apart; have := ends.finish; omega) name_
      obtain ⟨nm,at_,is⟩ := each (j+1) lt
      have row' := row_eq R e .empty
      have := is (Nat.succ_pos _) m (by rw [row'.2.2.2.2,R.strings.1,R.strings.2,row.spelt]; exact en)
      refine ⟨_,nm,m,e,at_,row.spelt ▸ row,?_,letters,le,stop⟩
      rw [this,row'.2.2.2.2,row.spelt]
      exact text
    · omega
  have pure_ (t : String) (s : List Std.U8) (h : s.map (·.val.toUInt8) = t.toUTF8.data.toList) (no : ∀ c ∈ t.toUTF8.data.toList, c ≠ 0) :
      ∀ (i : Nat) z, s[i]? = some z → z.val ≠ 0 := by
    intro i z e zero
    refine no 0 ?_ rfl
    rw [← h]
    exact List.mem_map.mpr ⟨z,List.mem_of_getElem? e,by rw [zero]; rfl⟩
  obtain ⟨r,nm,m,e,at_,row,text,letters,le,stop⟩ := find j jlt y there
  have m_ : m = y.«name».val.length := by
    by_contra c
    obtain ⟨z,e,zero⟩ := stop (by omega)
    exact pure_ _ _ label_ (by decide) m z e zero
  rw [m_,List.take_length,label_] at text
  obtain ⟨y',there',ro,rz,rf,rk⟩ := row.place
  rw [there] at there'; cases there'
  have rk : r.sh_type = y.sh_type := rk.elim And.left fun ⟨z,m,e⟩ => absurd e (plain z m)
  have facts := row_eq R e nm
  obtain ⟨z,zt,zroom⟩ := (set.room.identity v some_).1
  obtain ⟨_,_,_,fits⟩ := set.identity v some_
  obtain ⟨o',out',oo,os,_,_⟩ := set.sections _ _ zt
  rw [out] at out'; cases out'
  have wide := (fits z zt).2.2
  have small_ := (set.room.identity v some_).2
  have head_ : At (bytesOf new) o.offset.val (NoteBytes.idHead v.value.val) := by
    intro i q e
    have len : (NoteBytes.idHead v.value.val).length = 16 := by simp [NoteBytes.idHead,FileParts.little_length]
    have lt := (List.getElem?_eq_some_iff.mp e).1
    have is := left.note v some_ o out i (by omega)
    rw [ite_eq_left (by omega),e] at is
    simpa using At.of new _ q is
  refine ⟨x,o,read,out,?_⟩
  have start_ : (LinkFinish.rowOf (bytesOf new) (j+1) nm).start = o.offset.val := by rw [facts.2.2.1,ro]; exact eo
  rw [← start_]
  refine LinkFinish.identified (k := j+1) file at_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold LinkFinish.Row.allocated
    rw [facts.2.1,rf]
    simpa using ef
  · exact ByteArray.ext (Array.toList_inj.mp text)
  · intro i q at' alloc_ named
    have lt := (Array.getElem?_eq_some_iff.mp at').1
    rw [count_] at lt
    have e' := List.getElem?_eq_getElem lt
    obtain ⟨nm',is,_⟩ := each i lt
    rw [at'] at is
    obtain rfl := Option.some.inj is
    have facts' := row_eq R e' nm'
    have flag : rows[i].sh_flags.val &&& 2 ≠ 0 := by
      unfold LinkFinish.Row.allocated at alloc_
      rw [facts'.2.1] at alloc_
      simpa using alloc_
    rcases kind_of R.table ends i _ e' with ⟨_,_,f⟩ | ⟨j',id',_,rfl,at1,_,_⟩ | ⟨_,f,_⟩
    · rw [f] at flag; simp at flag
    · obtain ⟨lt',is'⟩ := List.getElem?_eq_some_iff.mp at1
      have there2 := List.getElem?_eq_getElem (ends.valid _ (List.getElem_mem lt'))
      obtain ⟨r2,nm2,m2,e2,at2,row2,text2,letters2,_,_⟩ := find j' lt' _ there2
      rw [at'] at at2
      have nm_ : nm' = nm2 := congrArg LinkFinish.Row.name (Option.some.inj at2)
      rw [e'] at e2; cases e2
      obtain ⟨y2,there3,_,_,rf2,_⟩ := row2.place
      rw [there2] at there3; cases there3
      have hit := label.alone v some_ _ (List.getElem_mem lt') _ there2 (rf2 ▸ flag) m2 letters2 (by
        rw [← text2,← nm_]
        exact congrArg (fun b : ByteArray => b.data.toList) named)
      have both : SectionRows.number w.tail.order.val[j'] = SectionRows.number w.tail.order.val[j] := hit.trans same.symm
      have := (List.Nodup.getElem_inj_iff label.distinct (i := j') (j := j) (hi := by simpa using lt') (hj := by simpa using jlt)).mp (by simpa using both)
      omega
    · rw [f] at flag; simp at flag
  · rw [facts.1,rk]; exact ek
  · rw [facts.2.2.2.1,rz,es]; omega
  · rw [start_,R.format]
    unfold NoteBytes.idHead at head_
    exact head_.append.1.append.1.append.1.number (by omega)
  · rw [start_,R.format]
    unfold NoteBytes.idHead at head_
    have two := head_.append.1.append.1.append.2
    rw [FileParts.little_length] at two
    exact two.number (by omega)
  · -- The room behind the header is still empty.
    rw [start_,facts.2.2.2.1,rz,es]
    intro i lo hi
    obtain ⟨note_,_,_,here⟩ := set.identity v some_
    obtain ⟨o',out',_,_,et,ef'⟩ := set.sections _ _ zt
    rw [out] at out'; cases out'
    have zero := blank _ note_ i ⟨o,out,by rw [et]; exact (here z zt).1,by rw [ef']; exact (here z zt).2.1,by omega,by omega⟩
    have is := left.note v some_ o out (i-o.offset.val) (by omega)
    rw [ite_eq_right (by omega),show o.offset.val + (i-o.offset.val) = i by omega] at is
    have same : (bytesOf new).data[i]? = (bytesOf old).data[i]? := by rw [byte,byte,is]
    exact LinkFinish.bytes_zero (same.trans zero)

#print axioms readable
#print axioms identified
end HeaderImage
