import ParseObject
import ParseReference
import BaldStage

/-! The parser and the reference read the same tables. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open Relr.Elf (number)
open Relr.Elf.Objects (readInfoAs FileInfo Section sectionCount sectionNames)
open LinkObjects (Tables SectionRow StringBytes)

/-- A field of a row, as the reference reads it. -/
theorem cell {l : List Std.U8} {p N k n : Nat} (fits : p+N ≤ l.length) (room : k+n ≤ N) :
    unsigned (field (field l p N) k n) = number (bytes l) (p+k) n := by
  rw [field_field _ _ _ _ _ room,LinkFields.number_unsigned _ _ _ (by omega)]

/-- One section header, read by both. -/
structure Row (b : ByteArray) (p : Nat) (x : bald_elf_abi.Shdr) (s : Section) : Prop where
  label : x.sh_name.val = number b p 4
  align : x.sh_addralign.val = number b (p+48) 8
  kind : x.sh_type.val = s.kind
  flags : x.sh_flags.val = s.flags
  start : x.sh_offset.val = s.start
  size : x.sh_size.val = s.size
  link : x.sh_link.val = s.link
  info : x.sh_info.val = s.info
  stride : x.sh_entsize.val = s.stride

theorem rows_agree {d : Slice Std.U8} {hs f} (headers : HeadersOf d hs) (tables : Tables (bytes d.val) f) :
    hs.sections.val.length = f.sections.size ∧ ∀ (i : Nat) x, hs.sections.val[i]? = some x →
      ∃ s, f.sections[i]? = some s ∧ s.index = i ∧ Row (bytes d.val) (number (bytes d.val) 40 8 + i*64) x s := by
  obtain ⟨count,_,rows,_⟩ := tables
  refine ⟨headers.count.trans count.symm,?_⟩
  intro i x here
  have lt := (List.getElem?_eq_some_iff.mp here).1
  have lt' : i < f.sections.size := by rw [count,← headers.count]; exact lt
  have get := Array.getElem?_eq_getElem lt'
  have there := rows i _ get
  have row := headers.sections.row i x here
  unfold SectionRow at there
  dsimp only at there
  generalize number (bytes d.val) 40 8 + i*64 = p at there row ⊢
  generalize f.sections[i] = s at get there ⊢
  obtain ⟨room,index,a,b,c,d',e,g,k⟩ := there
  rw [bytes_size] at room
  exact ⟨s,get,index,row.label.trans (cell room (by decide)),row.align.trans (cell room (by decide)),
    row.kind.trans ((cell room (by decide)).trans a.symm),row.flags.trans ((cell room (by decide)).trans b.symm),
    row.start.trans ((cell room (by decide)).trans c.symm),row.size.trans ((cell room (by decide)).trans d'.symm),
    row.link.trans ((cell room (by decide)).trans e.symm),row.info.trans ((cell room (by decide)).trans g.symm),
    row.stride.trans ((cell room (by decide)).trans k.symm)⟩

/-- A list where one element at most passes a test. -/
theorem lone {α : Type} {l : List α} {p : α → Bool} (h : (l.filter p).length ≤ 1) {i j : Nat} {x y}
    (a : l[i]? = some x) (b : l[j]? = some y) (px : p x = true) (py : p y = true) : i = j := by
  have short : l.countP p ≤ 1 := by rwa [List.countP_eq_length_filter]
  have apart {i j : Nat} {x y} (a : l[i]? = some x) (b : l[j]? = some y) (px : p x = true) (py : p y = true) (lt : i < j) :
      False := by
    obtain ⟨li,rfl⟩ := List.getElem?_eq_some_iff.mp a
    obtain ⟨lj,rfl⟩ := List.getElem?_eq_some_iff.mp b
    have cut : l.countP p = (l.take j).countP p + (l.drop j).countP p := by
      rw [← List.countP_append,List.take_append_drop]
    have one : 0 < (l.take j).countP p := List.countP_pos_iff.mpr ⟨l[i],List.mem_take_iff_getElem.mpr ⟨i,by omega,rfl⟩,px⟩
    have two : 0 < (l.drop j).countP p :=
      List.countP_pos_iff.mpr ⟨l[j],by rw [List.drop_eq_getElem_cons lj]; exact .head _,py⟩
    omega
  rcases Nat.lt_trichotomy i j with lt | eq | lt
  · exact (apart a b px py lt).elim
  · exact eq
  · exact (apart b a py px lt).elim

private theorem bytes_array (l : List Std.U8) : (bytes l).data = (l.map raw).toArray := by simp [bytes]

theorem byte_at {l : List Std.U8} {k : Nat} (h : k < l.length) : Relr.Elf.bytes (bytes l) k = l[k].val := by
  have h' : k < (bytes l).size := by simpa using h
  simp only [Relr.Elf.bytes,h',↓reduceDIte]
  change ((bytes l).data[k]).toNat = _
  simp [bytes_array,raw]

/-- The string at an offset of a table. -/
theorem text_of {d t : Slice Std.U8} {start size off : Nat} {spelling : List Nat} (whole : t.val = field d.val start size)
    (h : StringBytes (bytes d.val) (start+off) (start+size) spelling) : BaldStage.text t off = spelling := by
  obtain ⟨fits,room,stop,each⟩ := h
  rw [bytes_size] at fits
  unfold BaldStage.text
  have cut : (t.val.drop off).map (·.val) = spelling ++ 0 :: ((t.val.drop (off+spelling.length+1)).map (·.val)) := by
    apply List.ext_getElem
    · rw [whole]; simp [field]; omega
    · intro j a b
      have lt : off + j < size := by rw [whole] at a; simp [field] at a; omega
      have here : ((t.val.drop off).map (·.val))[j] = Relr.Elf.bytes (bytes d.val) (start+off+j) := by
        rw [byte_at (by omega)]
        simp [whole,field,Nat.add_assoc]
      rw [here]
      rcases Nat.lt_trichotomy j spelling.length with lt | eq | gt
      · rw [List.getElem_append_left lt]
        exact (each j lt).1.symm
      · subst eq
        rw [stop]
        simp
      · rw [List.getElem_append_right (by omega)]
        obtain ⟨m,rfl⟩ : ∃ m, j = spelling.length + (m+1) := ⟨j-spelling.length-1,by omega⟩
        rw [byte_at (by omega)]
        have eq : spelling.length + (m+1) - spelling.length = m+1 := by omega
        simp only [eq,List.getElem_cons_succ]
        simp [whole,field]
        congr 2
        omega
  rw [cut,List.takeWhile_append_of_pos]
  · simp
  · intro c mem
    obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    simpa using (each j lt).2

/-- The object as a type of the crate that the stages use. Aeneas translates
the types once for each root crate. -/
def shdr (x : bald_elf_abi.Shdr) : bald_output_apply_types.bald_elf_abi.Shdr :=
  ⟨x.sh_name,x.sh_type,x.sh_flags,x.sh_addr,x.sh_offset,x.sh_size,x.sh_link,x.sh_info,x.sh_addralign,x.sh_entsize⟩

def sym (x : bald_elf_abi.Sym) : bald_output_apply_types.bald_elf_abi.Sym :=
  ⟨x.st_name,x.st_info,x.st_other,x.st_shndx,x.st_value,x.st_size⟩

variable {σ : Type} [Foreign σ] [Calls σ] {τ : Type} [bald_output_apply_types.Foreign τ]

/-- Both are the same object, as far as ReadsTables can tell. -/
structure Carried (a : bald_input_types.ObjectFile (σ := σ))
    (u : bald_output_apply_types.bald_input_types.ObjectFile (σ := τ)) : Prop where
  data : u.data = a.data
  sections : u.sections.val = a.sections.val.map shdr
  shstrtab : u.shstrtab = a.shstrtab
  symbols : u.symbols.val = a.symbols.val.map sym
  strtab : u.strtab = a.strtab
  shndx_ext : u.shndx_ext = a.shndx_ext
  first_global : u.first_global = a.first_global

theorem bytes_of (s : Slice Std.U8) : BaldStage.bytesOf s = bytes s.val := by
  apply ByteArray.ext
  rw [bytes_array]
  show (s.val.map fun x => x.val.toUInt8).toArray = _
  refine congrArg List.toArray (List.map_congr_left ?_)
  intro x _
  apply UInt8.toNat.inj
  simp [raw]

open BaldStage in
omit [Calls σ] in
theorem sections_read {d : Slice Std.U8} {hs f scan t} {a : bald_input_types.ObjectFile (σ := σ)}
    {u : Parsed τ} (o : ObjectOf d hs scan t a) (same_ : Carried a u.file) (tables : Tables (bytes d.val) f) :
    List.Forall₂ SameSection u.file.sections.val f.sections.toList := by
  obtain ⟨len,rows⟩ := rows_agree o.headers tables
  have len' := o.repaired.length_eq
  rw [List.forall₂_iff_get]
  refine ⟨by rw [same_.sections]; simp; omega,?_⟩
  intro i l r
  have li : i < hs.sections.val.length := by simp at r; omega
  have la : i < a.sections.val.length := by omega
  obtain ⟨s,get,_,row⟩ := rows i _ (List.getElem?_eq_getElem li)
  have here := same_kind ((List.forall₂_iff_get.mp o.repaired).2 i li la)
  simp only [List.get_eq_getElem] at here ⊢
  have e : f.sections.toList[i] = s := by
    rw [Array.getElem_toList]
    exact Option.some.inj ((Array.getElem?_eq_getElem (by simpa using r)).symm.trans get)
  have e' : u.file.sections.val[i] = shdr a.sections.val[i] := by simp [same_.sections]
  rw [e,e']
  obtain ⟨_,b,c,d,e,f,g,h⟩ := here
  exact ⟨by simp only [shdr,b]; exact row.kind,by simp only [shdr,c]; exact row.flags,by simp only [shdr,d]; exact row.start,
    by simp only [shdr,e]; exact row.size,by simp only [shdr,f]; exact row.link,by simp only [shdr,g]; exact row.info,
    by simp only [shdr,h]; exact row.stride⟩

omit [Calls σ] in
/-- A section of the parsed object, its header in the file and the reference's section. -/
theorem section_read {d : Slice Std.U8} {hs f scan t} {a : bald_input_types.ObjectFile (σ := σ)}
    (o : ObjectOf d hs scan t a) (tables : Tables (bytes d.val) f) {i : Nat} {y} (here : a.sections.val[i]? = some y) :
    ∃ x s, (y = x ∨ Repaired x y) ∧ f.sections[i]? = some s ∧ s.index = i ∧
      Row (bytes d.val) (number (bytes d.val) 40 8 + i*64) x s := by
  obtain ⟨la,rfl⟩ := List.getElem?_eq_some_iff.mp here
  have li : i < hs.sections.val.length := by rw [o.repaired.length_eq]; exact la
  obtain ⟨s,get,index,row⟩ := (rows_agree o.headers tables).2 i _ (List.getElem?_eq_getElem li)
  exact ⟨_,s,(List.forall₂_iff_get.mp o.repaired).2 i li la,get,index,row⟩

omit [Calls σ] in
theorem names_read {d : Slice Std.U8} {hs f scan t} {a : bald_input_types.ObjectFile (σ := σ)}
    {u : BaldStage.Parsed τ} (o : ObjectOf d hs scan t a) (same_ : Carried a u.file) (tables : Tables (bytes d.val) f)
    (zero : ∀ s ∈ f.sections.toList, s.index = 0 → s.kind = 0) :
    ∀ i h, u.file.sections.val[i]? = some h →
      (∀ a, a = number (bytes d.val) (number (bytes d.val) 40 8 + 64*i + 48) 8 → (a = 0 ∨ ∃ k, a = 2^k) →
        h.sh_addralign.val = a) ∧
      ∀ t, f.sections[sectionNames (bytes d.val)]? = some t → t.kind = 3 →
        ∀ n, Relr.Elf.Objects.nameAt (bytes d.val) t (number (bytes d.val) (number (bytes d.val) 40 8 + 64*i) 4) = .ok n →
          BaldStage.text u.file.shstrtab h.sh_name.val = n := by
  intro i h here
  rw [same_.sections,List.getElem?_map] at here
  obtain ⟨y,there,rfl⟩ := Option.map_eq_some_iff.mp here
  obtain ⟨x,s,repaired,_,_,row⟩ := section_read o tables there
  rw [Nat.mul_comm 64 i]
  constructor
  · intro n eq power
    have eq := eq.trans row.align.symm
    rw [eq] at power ⊢
    have : y = x := repaired.elim id fun r => r.kept power
    rw [this]; rfl
  · intro names get kind n ok
    have label : (shdr y).sh_name.val = number (bytes d.val) (number (bytes d.val) 40 8 + i*64) 4 := by
      rw [← row.label]; exact congrArg _ (same_kind repaired).1
    rw [← label] at ok
    rw [same_.shstrtab,o.shstrtab]
    have at_ := o.headers.names
    unfold NamesAt at at_
    have index := (tables.2.2.1 _ _ get).2.1
    split at at_
    · rename_i none_
      have := zero names (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact get)) (index.trans none_)
      omega
    · obtain ⟨_,_,_,whole,_⟩ := at_
      have row := tables.2.2.1 _ _ get
      unfold SectionRow at row
      obtain ⟨_,_,_,_,start,size,_⟩ := row
      refine text_of (whole.trans ?_) (LinkObjects.string_iff.mp ok)
      rw [start,size]

/-- What the parser and the reference chose as the symbol table. -/
structure Paired (d : Slice Std.U8) (f : FileInfo) (a : bald_input_types.ObjectFile (σ := σ)) (st : Section)
    (extra : Option Section) (raw : List bald_elf_abi.Sym) : Prop where
  many : raw.length = f.symbols.size
  rows : Table 24 SymOf d.val st.start raw
  symbols : a.symbols.val = raw.map common
  first : a.first_global.val = st.info
  strings : ∃ s, f.sections[st.link]? = some s ∧ s.start + s.size ≤ d.val.length ∧
    ((a.strtab.val = field d.val s.start s.size ∧ Bounded a.strtab.val) ∨ s.size = 0 ∧ a.strtab.val = [0#u8])
  extended : ∀ t, extra = some t → raw.length ≤ a.shndx_ext.val.length ∧
    Table 4 (fun l x => x.val = unsigned l) d.val t.start a.shndx_ext.val

omit [Calls σ] in
theorem paired {d : Slice Std.U8} {hs f scan t} {a : bald_input_types.ObjectFile (σ := σ)}
    (o : ObjectOf d hs scan t a) (tables : Tables (bytes d.val) f) {st : Section} {extra}
    (only_ : f.sections.toList.filter (fun s => s.kind == 2) = [st]) (index : st.index = f.table)
    (more : Relr.Elf.Objects.indexTable (bytes d.val) f.sections st = .ok extra) :
    f.sections[f.table]? = some st ∧ st.size = f.symbols.size * 24 ∧ ∃ raw, Paired d f a st extra raw := by
  have find {i : Nat} {y} (h : a.sections.val[i]? = some y) := section_read o tables h
  have back {i : Nat} {s} (h : f.sections[i]? = some s) : ∃ y, a.sections.val[i]? = some y ∧ y.sh_type.val = s.kind := by
    have lt : i < a.sections.val.length := by
      rw [← o.repaired.length_eq,(rows_agree o.headers tables).1]
      exact (Array.getElem?_eq_some_iff.mp h).1
    have here := List.getElem?_eq_getElem lt
    obtain ⟨x,s',r,get,_,row⟩ := find here
    cases h.symm.trans get
    exact ⟨_,here,by rw [(same_kind r).2.1]; exact row.kind⟩
  have mem : st ∈ f.sections.toList.filter (fun s => s.kind == 2) := by rw [only_]; exact .head _
  obtain ⟨mem,kind⟩ := List.mem_filter.mp mem
  have kind : st.kind = 2 := by simpa using kind
  obtain ⟨j,slot⟩ := List.mem_iff_getElem?.mp mem
  have slot' : f.sections[j]? = some st := by rwa [Array.getElem?_toList] at slot
  obtain rfl : j = f.table := (tables.2.2.1 _ _ slot').2.1.symm.trans index
  have size : st.size = f.symbols.size * 24 := by
    obtain ⟨_,_,_,st',_,get,_,_,_,_,_,_,size,_⟩ := tables
    cases slot'.symm.trans get
    rw [ite_eq_left kind] at size
    exact size.symm
  refine ⟨slot',size,?_⟩
  obtain ⟨y0,here0,kind0⟩ := back slot'
  have lt0 := (List.getElem?_eq_some_iff.mp here0).1
  cases table : scan.symtab with
  | none => exact (o.seen.noTable table _ _ lt0 here0 (kind0.trans kind)).elim
  | some i =>
    have at_ : i.val = f.table := by
      obtain ⟨_,y,here,ky⟩ := o.seen.table i table
      obtain ⟨x,s,r,get,_,row⟩ := find here
      refine lone (l := f.sections.toList) (p := fun s => s.kind == 2) (by rw [only_]; simp)
        (by rw [Array.getElem?_toList]; exact get) slot ?_ (by simp [kind])
      rw [(same_kind r).2.1,row.kind] at ky
      simp [ky]
    obtain ⟨x,here,_,⟨raw,len,rows,moved⟩,first,strings,no,ext⟩ := o.tables.some_ i table
    rw [at_] at here
    obtain ⟨x0,s,r,get,_,row⟩ := find here
    cases slot'.symm.trans get
    obtain ⟨_,_,_,e1,e2,e3,e4,_⟩ := same_kind r
    refine ⟨raw,?_,?_,?_,?_,?_,?_⟩
    · rw [e2,row.size,size] at len; omega
    · rw [← row.start,← e1]; exact rows
    · rw [o.symbols]; exact moved
    · rw [o.first_global,first,e4]; exact row.info
    · obtain ⟨y,got,_,fits,which⟩ := strings
      rw [e3,row.link] at got
      obtain ⟨x1,s1,r1,get1,_,row1⟩ := find got
      obtain ⟨_,_,_,f1,f2,_⟩ := same_kind r1
      rw [f1,f2,row1.start,row1.size] at fits which
      refine ⟨s1,get1,fits,?_⟩
      rw [o.strtab]
      exact which
    · rintro w rfl
      obtain ⟨only18,link⟩ := extra_of more
      have mem : w ∈ f.sections.toList.filter (·.kind == 18) := by rw [only18]; exact .head _
      obtain ⟨mem,k18⟩ := List.mem_filter.mp mem
      have k18 : w.kind = 18 := by simpa using k18
      obtain ⟨j,slot2⟩ := List.mem_iff_getElem?.mp mem
      have slot2' : f.sections[j]? = some w := by rwa [Array.getElem?_toList] at slot2
      cases e : scan.shndx_ext with
      | none =>
        obtain ⟨y,there,ky⟩ := back slot2'
        obtain ⟨_,s2,r2,get2,_,row2⟩ := find there
        cases slot2'.symm.trans get2
        obtain ⟨i',ei,ne⟩ := o.seen.noExtra e _ _ (List.getElem?_eq_some_iff.mp there).1 there (ky.trans k18)
        cases table.symm.trans ei
        rw [(same_kind r2).2.2.2.2.2.1,row2.link,link,index,at_] at ne
        exact (ne rfl).elim
      | some p =>
        obtain ⟨j',n⟩ := p
        obtain ⟨y,there,ind⟩ := ext _ e
        obtain ⟨_,z,there',kz,_⟩ := o.seen.extra _ _ e
        cases there.symm.trans there'
        obtain ⟨_,s2,r2,get2,_,row2⟩ := find there
        have : j'.val = j := by
          refine lone (l := f.sections.toList) (p := fun s => s.kind == 18) (by rw [only18]; simp)
            (by rw [Array.getElem?_toList]; exact get2) slot2 ?_ (by simp [k18])
          rw [(same_kind r2).2.1,row2.kind] at kz
          simp [kz]
        dsimp only at there get2 this
        rw [this] at get2
        cases slot2'.symm.trans get2
        have rows := ind.rows
        rw [(same_kind r2).2.2.2.1,row2.start] at rows
        rw [o.shndx_ext]
        refine ⟨?_,rows⟩
        have := ind.many
        rw [moved] at this
        simpa using this

/-- The three kinds of section index that the reference accepts. -/
theorem resolved {b : ByteArray} {extra : Option Section} {i raw sect : Nat}
    (h : Relr.Elf.Objects.resolveIndex b extra i raw = .ok sect) :
    (raw = 0xffff ∧ 0xff00 ≤ sect ∧ ∃ t, extra = some t ∧ sect = number b (t.start + 4*i) 4) ∨
    (raw < 0xff00 ∧ sect = raw) ∨
    ((raw = 0xfff1 ∨ raw = 0xfff2 ∨ raw = 0xff02) ∧ sect = 0x100000000 + raw) := by
  unfold Relr.Elf.Objects.resolveIndex at h
  dsimp only at h
  split at h
  · rename_i eq
    obtain ⟨_,check,h⟩ := LinkObjects.bind_read h
    have check := LinkObjects.checked check
    simp only [pure,Except.pure,Except.ok.injEq] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at check
    refine .inl ⟨by simpa using eq,h ▸ check.1,?_⟩
    cases extra with
    | none => simp at check
    | some t => exact ⟨t,rfl,h.symm⟩
  · obtain ⟨_,_,h⟩ := LinkObjects.bind_read h
    split at h
    · obtain ⟨_,_,h⟩ := LinkObjects.bind_read h
      simp only [pure,Except.pure,Except.ok.injEq] at h
      exact .inr (.inl ⟨by assumption,h.symm⟩)
    · obtain ⟨_,check,h⟩ := LinkObjects.bind_read h
      have check := LinkObjects.checked check
      simp only [pure,Except.pure,Except.ok.injEq] at h
      simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at check
      exact .inr (.inr ⟨by omega,h.symm⟩)

theorem number_small (b : ByteArray) (p : Nat) : number b p 4 < 2^32 := by
  have byte (k : Nat) : Relr.Elf.bytes b k < 256 := by
    unfold Relr.Elf.bytes
    split
    · exact UInt8.toNat_lt _
    · omega
  simp only [number,Relr.Store.read,List.range_succ,List.range_zero,List.nil_append,List.cons_append,List.map_cons,
    List.map_nil,Relr.value]
  have := byte (p+0)
  have := byte (p+1)
  have := byte (p+2)
  have := byte (p+3)
  omega

open BaldStage in
omit [Calls σ] in
theorem symbol_read {d : Slice Std.U8} {f : FileInfo} {a : bald_input_types.ObjectFile (σ := σ)} {st extra raw}
    {u : Parsed τ} (same_ : Carried a u.file) (tables : Tables (bytes d.val) f) (pair : Paired d f a st extra raw)
    (kind : number (bytes d.val) 16 2 = 1)
    (table : f.sections[f.table]? = some st) (more : Relr.Elf.Objects.indexTable (bytes d.val) f.sections st = .ok extra)
    {i : Nat} {x s} (here : u.file.symbols.val[i]? = some x) (there : f.symbols[i]? = some s) :
    SameSymbol u.file i x s := by
  have lt : i < raw.length := by rw [pair.many]; exact (Array.getElem?_eq_some_iff.mp there).1
  have get := List.getElem?_eq_getElem lt
  generalize raw[i] = r at get
  have shown : x = sym (common r) := by
    rw [same_.symbols,pair.symbols,List.getElem?_map,List.getElem?_map,get] at here
    exact (Option.some.inj here).symm
  have row := pair.rows.row i r get
  have room := pair.rows.fits
  have fits : st.start + i*24 + 24 ≤ d.val.length := by
    have : i*24 + 24 ≤ raw.length*24 := by omega
    omega
  obtain ⟨st',strings,get',_,_,gets,_,srow,_⟩ := tables.symbol there
  cases table.symm.trans get'
  obtain ⟨strings',gets',extent,whole⟩ := pair.strings
  replace whole := whole.imp And.left And.left
  cases gets.symm.trans gets'
  unfold LinkObjects.SymbolRow at srow
  dsimp only at srow
  generalize st.start + i*24 = p at srow row fits
  obtain ⟨_,spelled,ix,info,other,value,size⟩ := srow
  have label := row.label.trans (cell fits (by decide))
  have rawIndex := row.sect.trans (cell fits (by decide))
  have ix := tables.index ix
  rw [kind,ite_eq_left (by rfl)] at ix
  obtain ⟨extra',ix',res⟩ := ix
  cases more.symm.trans ix'
  have same_name : (common r).st_name = r.st_name ∧ (common r).st_info = r.st_info ∧ (common r).st_other = r.st_other ∧
      (common r).st_value = r.st_value ∧ (common r).st_size = r.st_size := by
    unfold common; split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨c1,c2,c3,c4,c5⟩ := same_name
  subst shown
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · show text u.file.strtab (common r).st_name.val = _
    rw [same_.strtab,c1,label]
    refine text_of (whole.resolve_right fun zero => ?_) spelled
    have := spelled.2.1
    omega
  · obtain ⟨n,val⟩ : ∃ n : Std.Usize, n.val = i := by
      have small : i < a.symbols.len.val := by
        show i < a.symbols.val.length
        rw [pair.symbols,List.length_map]; exact lt
      have big := a.symbols.len.hBounds
      exact ⟨Std.UScalar.ofNatCore i (small.trans big),Std.UScalar.ofNatCore_val_eq _⟩
    refine ⟨n,?_⟩
    have load : Slice.index_usize u.file.symbols n = ok (sym (common r)) := by
      simp only [Slice.index_usize,Slice.getElem?_Usize_eq,val,here]
    unfold bald_output_apply_types.bald_input_types.ObjectFile.sym_shndx
    rw [load]
    simp only [Std.bind_ok]
    have shape : (sym (common r)).st_shndx = (common r).st_shndx := rfl
    rw [← rawIndex] at res
    have reserved : (bald_output_apply_types.bald_elf_types.SHN_XINDEX).val = 0xffff := by
      simp [bald_output_apply_types.bald_elf_types.SHN_XINDEX]
    rcases resolved res with ⟨escape,big,t,rfl,eq⟩ | ⟨low,eq⟩ | ⟨which,eq⟩
    · have keep : common r = r := by unfold common; rw [ite_eq_right (by omega)]
      rw [keep]
      rw [ite_eq_left (show (sym r).st_shndx = _ from UScalar.eq_of_val_eq (escape.trans reserved.symm))]
      obtain ⟨many,words⟩ := pair.extended t rfl
      have le : i < a.shndx_ext.val.length := by omega
      have word := words.row i _ (List.getElem?_eq_getElem le)
      have fit := words.fits
      refine ⟨a.shndx_ext.val[i],val,?_,?_⟩
      · rw [same_.shndx_ext]
        simp only [Slice.index_usize,Slice.getElem?_Usize_eq,val,List.getElem?_eq_getElem le]
      · have : a.shndx_ext.val[i].val = s.sect := by
          rw [word,← LinkFields.number_unsigned _ _ _ (by omega),eq,Nat.mul_comm]
        rw [this]
        have lt := number_small (bytes d.val) (t.start+4*i)
        unfold index
        rw [ite_eq_right (by show ¬(_ ∧ r.st_shndx.val ≠ _); omega)]
        rw [ite_eq_right (by unfold LinkIndex.inputLargeCommon; omega)]
    · have keep : common r = r := by unfold common; rw [ite_eq_right (by omega)]
      rw [keep]
      have ne : (sym r).st_shndx ≠ bald_output_apply_types.bald_elf_types.SHN_XINDEX := by
        intro e
        have : r.st_shndx.val = _ := congrArg UScalar.val e
        omega
      rw [ite_eq_right ne]
      refine ⟨_,val,rfl,?_⟩
      have wide : (UScalar.cast .U32 (sym r).st_shndx : Std.U32).val = r.st_shndx.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le r.st_shndx.hBounds (by decide))
      unfold index
      rw [wide,ite_eq_right (by show ¬(_ ≤ r.st_shndx.val ∧ _); omega),
        ite_eq_right (by unfold LinkIndex.inputLargeCommon; omega),eq]
    · have ne : (sym (common r)).st_shndx ≠ bald_output_apply_types.bald_elf_types.SHN_XINDEX := by
        intro e
        have e : (common r).st_shndx.val = _ := congrArg UScalar.val e
        unfold common at e
        split at e
        · simp at e reserved; omega
        · omega
      rw [ite_eq_right ne]
      refine ⟨_,val,rfl,?_⟩
      have wide : (UScalar.cast .U32 (sym (common r)).st_shndx : Std.U32).val = (common r).st_shndx.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (common r).st_shndx.hBounds (by decide))
      have now : (common r).st_shndx.val = if r.st_shndx.val = 0xff02 then 0xfff2 else r.st_shndx.val := by
        unfold common; split <;> rfl
      unfold index LinkIndex.inputLargeCommon LinkIndex.inputCommon
      rw [wide,shape,now,eq]
      rcases which with v | v | v <;> simp [v]
  · show (common r).st_info.val = _
    rw [c2,info]; exact row.info.trans (cell fits (by decide))
  · show (common r).st_other.val = _
    rw [c3,other]; exact row.other.trans (cell fits (by decide))
  · show (common r).st_value.val = _
    rw [c4,value]; exact row.value.trans (cell fits (by decide))
  · show (common r).st_size.val = _
    rw [c5,size]; exact row.size.trans (cell fits (by decide))

open BaldStage in
omit [Calls σ] in
theorem reads_of {d : Slice Std.U8} {hs f scan t} {a : bald_input_types.ObjectFile (σ := σ)}
    {u : Parsed τ} (o : ObjectOf d hs scan t a) (same_ : Carried a u.file)
    (ok : readInfoAs 8 1 (bytes d.val) = .ok f) : ReadsTables u (bytes d.val) f := by
  obtain ⟨head,chosen,inside⟩ := header_of ok
  have tables := LinkObjects.tables ok
  have whole : bytesOf u.file.data = bytes d.val := by rw [bytes_of,same_.data,o.data]
  have named := names_read o same_ tables fun s mem => (inside s mem).1
  rcases chosen with ⟨st,only_,index,extra,more⟩ | ⟨free,zero,empty⟩
  · obtain ⟨table,size,raw,pair⟩ := paired o tables only_ index more
    refine ⟨ok,whole,sections_read o same_ tables,named,⟨?_,?_⟩,?_⟩
    · rw [same_.symbols,pair.symbols,List.length_map,List.length_map,pair.many]
    · intro i x s here there
      exact symbol_read same_ tables pair head.relocatable table more here there
    · intro ordered i s here
      have first : LinkObjects.firstNonlocal f = st.info := by simp [LinkObjects.firstNonlocal,table]
      simp only [LinkObjects.orderedBindings,first,Bool.and_eq_true] at ordered
      have this : (decide (i < st.info) == (s.binding == 0)) = true := List.all_eq_true.mp ordered.2 (i,s) (by
        rw [← Array.getElem?_toList] at here
        exact List.mk_mem_indexed_iff_getElem?.mpr here)
      rw [same_.first_global,pair.first]
      have := beq_iff_eq.mp this
      constructor
      · intro zero
        rw [zero] at this
        exact of_decide_eq_true (this.trans rfl)
      · intro lt
        exact beq_iff_eq.mp (this.symm.trans (decide_eq_true lt))
  · have none_ : scan.symtab = none := by
      cases e : scan.symtab with
      | none => rfl
      | some i =>
        obtain ⟨_,y,here,ky⟩ := o.seen.table i e
        obtain ⟨x,s,r,get,_,row⟩ := section_read o tables here
        have := List.all_eq_true.mp free s (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact get))
        rw [(same_kind r).2.1,row.kind] at ky
        simp [Relr.Elf.Objects.symbolIndependent,ky] at this
    refine ⟨ok,whole,sections_read o same_ tables,named,⟨?_,?_⟩,?_⟩
    · rw [same_.symbols,o.symbols,(o.tables.none_ none_).1,empty]; rfl
    · intro i x s _ there; rw [empty] at there; simp at there
    · intro _ i s there; rw [empty] at there; simp at there

open BaldStage in
omit [Foreign σ] [Calls σ] in
/-- The contents of a section that both read lie in the file, unless its type says that it has none. -/
theorem contents_inside {u : Parsed τ} {b : ByteArray} {f : FileInfo} (reads : ReadsTables u b f) {i : Nat} {h}
    (here : u.file.sections.val[i]? = some h) (null : h.sh_type.val ≠ 0) (stored : h.sh_type.val ≠ 8) :
    h.sh_offset.val + h.sh_size.val ≤ u.file.data.val.length := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp here
  obtain ⟨len,each_⟩ := List.forall₂_iff_get.mp reads.sections
  have same_ := each_ i lt (by omega)
  simp only [List.get_eq_getElem,eq] at same_
  have inside := (header_of reads.read).2.2 _ (List.getElem_mem (by omega : i < f.sections.toList.length))
  have size : b.size = u.file.data.val.length := by rw [← reads.bytes,bytes_of,bytes_size]
  rw [same_.start,same_.size,← size]
  rw [same_.kind] at null stored
  omega

/-- What a run of the parser shows about an object that the reference reads, with what it gives to a relink cache. LLD's rules change the
references in a table with versions in its names, so in that mode there are none. -/
theorem object_stores_any (layouts : Layouts σ) {par storage options} {nm : Str} {d : Slice Std.U8} {a f} (mode : options.lld = true → a.versioned_globals = false)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) (ok : readInfoAs 8 1 (bytes d.val) = .ok f) :
    ∃ hs scan t, ObjectOf d hs scan t a ∧ RelocsBy options.lld par storage nm d scan t a ∧
      ∃ keys lookup o record ct, Metas keys t lookup options.prehashed_globals a.gsym_meta ∧
        GroupsOf storage d scan t keys lookup a o record ct ∧ Asked options o.headers t lookup ∧
          Handed options o.headers t lookup a.gsym_meta record ct := by
  obtain ⟨head,chosen,inside⟩ := header_of ok
  have tables := LinkObjects.tables ok
  have start := head.start
  have count := head.count
  exact object_any layouts mode
    ⟨head.elf64,head.little,head.machine,by omega,by omega⟩ (by
      intro hs headers
      obtain ⟨_,rows⟩ := rows_agree headers tables
      have in_ {i : Nat} {s} (h : f.sections[i]? = some s) : f.sections.toList[i]? = some s := by
        rwa [Array.getElem?_toList]
      constructor
      · intro i j x y hx hy kx ky
        obtain ⟨s,gs,_,rs⟩ := rows i x hx
        obtain ⟨w,gw,_,rw_⟩ := rows j y hy
        refine lone (l := f.sections.toList) (p := fun s => s.kind == 18) ?_ (in_ gs) (in_ gw)
          (by simp [← rs.kind,kx]) (by simp [← rw_.kind,ky])
        rcases chosen with ⟨st,_,_,extra,more⟩ | ⟨free,_⟩
        · cases extra with
          | none => rw [no_extra more]; simp
          | some t => rw [(extra_of more).1]; simp
        · have := List.all_eq_true.mp free s (List.mem_of_getElem? (in_ gs))
          simp [Relr.Elf.Objects.symbolIndependent,← rs.kind,kx] at this
      · intro x mem kind
        obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
        obtain ⟨s,gs,_,rs⟩ := rows i _ (List.getElem?_eq_getElem lt)
        have fits := (inside s (List.mem_of_getElem? (in_ gs))).2
        rw [rs.kind] at kind
        rw [rs.size]
        rw [bytes_size] at fits
        omega) run

/-- What a run of the parser shows about an object that the reference reads, with what it gives to a relink cache. -/
theorem object_stores (layouts : Layouts σ) {par storage options} {nm : Str} {d : Slice Std.U8} {a f} (gnu : options.lld = false)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) (ok : readInfoAs 8 1 (bytes d.val) = .ok f) :
    ∃ hs scan t, ObjectOf d hs scan t a ∧ RelocsOf par storage nm d scan t a ∧
      ∃ keys lookup o record ct, Metas keys t lookup options.prehashed_globals a.gsym_meta ∧
        GroupsOf storage d scan t keys lookup a o record ct ∧ Asked options o.headers t lookup ∧
          Handed options o.headers t lookup a.gsym_meta record ct := by
  obtain ⟨hs,scan,t,ob,relocs,rest⟩ := object_stores_any layouts (fun yes => by rw [gnu] at yes; cases yes) run ok
  exact ⟨hs,scan,t,ob,by rw [gnu] at relocs; exact relocs,rest⟩

/-- What a run of the parser shows about an object that the reference reads. -/
theorem object_run (layouts : Layouts σ) {par storage options} {nm : Str} {d : Slice Std.U8} {a f} (gnu : options.lld = false)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) (ok : readInfoAs 8 1 (bytes d.val) = .ok f) :
    ∃ hs scan t, ObjectOf d hs scan t a ∧ RelocsOf par storage nm d scan t a ∧
      ∃ keys lookup o record ct, Metas keys t lookup options.prehashed_globals a.gsym_meta ∧
        GroupsOf storage d scan t keys lookup a o record ct ∧ Asked options o.headers t lookup := by
  obtain ⟨hs,scan,t,ob,relocs,keys,lookup,o,record,ct,metas,g,looked,_⟩ := object_stores layouts gnu run ok
  exact ⟨hs,scan,t,ob,relocs,keys,lookup,o,record,ct,metas,g,looked⟩

/-- Bald reads the sections, symbols and names of an x86-64 object as the
reference does, for any options except lld's. -/
theorem object_file_reads (layouts : Layouts σ) {par storage options} {nm : Str} {d : Slice Std.U8} {a f}
    {u : BaldStage.Parsed τ} (gnu : options.lld = false)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) (same_ : Carried a u.file)
    (ok : readInfoAs 8 1 (bytes d.val) = .ok f) : BaldStage.ReadsTables u (bytes d.val) f := by
  obtain ⟨_,_,_,o,_⟩ := object_run layouts gnu run ok
  exact reads_of o same_ ok

/-- The same in either mode, and so for Bald by default: LLD's rules read an ordinary object as the reference does. With them, no name of the object has
a version. Such a name can be a reference to a default version (`f@@V`), which these rules shorten. -/
theorem object_file_reads_any (layouts : Layouts σ) {par storage options} {nm : Str} {d : Slice Std.U8} {a f}
    {u : BaldStage.Parsed τ} (mode : options.lld = true → a.versioned_globals = false)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) (same_ : Carried a u.file)
    (ok : readInfoAs 8 1 (bytes d.val) = .ok f) : BaldStage.ReadsTables u (bytes d.val) f := by
  obtain ⟨_,_,_,o,_⟩ := object_stores_any layouts mode run ok
  exact reads_of o same_ ok

#print axioms object_file_reads
#print axioms object_file_reads_any

end bald_input_parse
