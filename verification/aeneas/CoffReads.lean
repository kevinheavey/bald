import CoffAgain
import CoffFeatures
import CoffGroups
import CoffSections
import CoffWeak

/-! **An object file that Bald and the Lean linker accept is the same for both:** its symbols, and the names, flags, contents and
relocations of its sections. -/
open Aeneas Aeneas.Std Result bald_coff
open LinkBytes (bytes)
open Relr.Elf (number)
open CoffDeclare CoffNames CoffDecode CoffTable CoffSections
namespace CoffReads
set_option linter.unusedSimpArgs false

/-- What the Lean linker makes of a relocation that Bald reads. An x64 PAIR record has a number for the one before it. -/
def addReloc (machine : Option PeLink.Machine) (done : Array PeLink.Fixup) (r : bald_coff_types.Reloc) : CoreLink.Result (Array PeLink.Fixup) :=
  if machine == some .x64 && r.rtype.val == 15 then
    match done.back? with
    | some f => do
      CoreLink.require (f.kind == 14) "PAIR relocation without its partner"
      return done.pop.push { f with addend := CoreLink.signed 4 (show Std.U32 from r.symbol).val }
    | none => .error "PAIR relocation without its partner"
  else return done.push { offset := r.virtual_address.val, kind := r.rtype.val, target := (show Std.U32 from r.symbol).val }

theorem field_is {b : ByteArray} {p n : Nat} (room : p+n ≤ b.size) : CoreLink.field b p n = .ok (number b p n) := by
  unfold CoreLink.field
  rw [ite_eq_left room]

theorem add_exact {data : Slice Std.U8} {q : Nat} {r : bald_coff_types.Reloc} (rec : Record data q r) (room : q+10 ≤ data.val.length)
    (m : Option PeLink.Machine) (done : Array PeLink.Fixup) : PeLink.addFixup (bytes data.val) m done q = addReloc m done r := by
  have size := LinkBytes.bytes_size data.val
  unfold PeLink.addFixup addReloc
  rw [field_is (p := q+4) (by omega),field_is (p := q+8) (by omega),field_is (p := q) (by omega),← rec.offset,← rec.symbol,← rec.kind]
  rfl

theorem fold_exact {data : Slice Std.U8} {first : Nat} (m : Option PeLink.Machine) : ∀ (rs : List bald_coff_types.Reloc) (k : Nat) (done : Array PeLink.Fixup),
    (∀ j r, rs[j]? = some r → Record data (first+10*(k+j)) r ∧ first+10*(k+j)+10 ≤ data.val.length) →
    (List.range' k rs.length).foldlM (fun done k => PeLink.addFixup (bytes data.val) m done (first+10*k)) done = rs.foldlM (addReloc m) done := by
  intro rs
  induction rs with
  | nil => intro k done _; rfl
  | cons r rs ih =>
    intro k done all
    obtain ⟨rec,room⟩ := all 0 r rfl
    rw [Nat.add_zero] at rec room
    rw [List.length_cons,List.range'_succ,List.foldlM_cons,List.foldlM_cons,add_exact rec room]
    congr 1
    funext d
    refine ih (k+1) d fun j r hj => ?_
    have := all (j+1) r hj
    rw [show k+1+j = k+(j+1) by omega]; exact this

/-- Section `i` of Bald, with header `x`, is `s` of the Lean linker, before the group and with relocations that still name rows. -/
structure Section (obj : CoffObject) (h : PeLink.Header) (i : Std.Usize) (x : bald_coff_types.SectionHeader) (s : PeLink.Section) : Prop where
  name_ : ∃ t, CoffObject.section_name_at obj i = ok t ∧ s.name = text t.val
  flags : s.flags = PeLink.withoutAlign x.characteristics.val
  align : s.align = alignOf x.characteristics.val
  size : s.size = if PeLink.hasFlag x.characteristics.val 0x80 then max x.size_of_raw_data.val x.virtual_size.val else x.size_of_raw_data.val
  data : ∃ d, CoffObject.section_data obj x = ok d ∧ s.data = bytes d.val
  relocations : ∃ it rs, CoffObject.relocs obj i = ok it ∧
    (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter (Std.Array Std.U8 10#usize))
      bald_coff_types.RelocationTable.iter.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayU810Reloc).Yields it rs ∧
    rs.foldlM (addReloc h.machine) #[] = .ok s.fixups

theorem align_exact {flags : Nat} {a : Option Nat} (h : PeLink.alignment flags = .ok a) : a = alignOf flags := by
  unfold PeLink.alignment at h
  dsimp only at h
  obtain ⟨_,_,h⟩ := CoreLink.bind_ok.mp h
  cases h
  unfold alignOf
  simp

theorem section_exact {data : Slice Std.U8} {h : PeLink.Header} {obj : CoffObject} {n i : Nat} {j : Std.Usize} {f} {x : bald_coff_types.SectionHeader}
    {s : PeLink.Section} (is : obj.data = data) (kept : CoffLong.Kept obj.long_section_names n f) (ji : j.val = i)
    (here : (Sections.list obj.sections)[i]? = some x) (good : CoffNamed.Good data h x (f i)) (at_ : At data (h.first+40*i) x)
    (lean : PeLink.sectionAt (bytes data.val) h i = .ok s) : Section obj h j x s := by
  subst ji
  obtain ⟨t,named,_,same⟩ := CoffNamed.name_exact is kept j here good
  unfold PeLink.sectionAt at lean
  dsimp only at lean
  obtain ⟨title,ht,lean⟩ := CoreLink.bind_ok.mp lean
  have lean := PeLink.label_ok.mp lean
  obtain ⟨flags,hf,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨address,_,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨_,_,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨raw,hr,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨start,hs,lean⟩ := CoreLink.bind_ok.mp lean
  have fv := (PeLink.field_ok hf).2
  have rv := (PeLink.field_ok hr).2
  have sv := (PeLink.field_ok hs).2
  have parts : ∃ d extent first count fixups a, (if PeLink.hasFlag flags 0x80 || start == 0 then pure .empty else CoreLink.slice (bytes data.val) start raw) = Except.ok d ∧
      CoreLink.field (bytes data.val) (h.first+40*j.val+8) 4 = .ok extent ∧ PeLink.relocations (bytes data.val) (h.first+40*j.val) flags = .ok (first,count) ∧
      (count = 0 ∨ first ≠ 0 ∧ first+10*count ≤ (bytes data.val).size) ∧
      (Array.range count).foldlM (fun done k => PeLink.addFixup (bytes data.val) h.machine done (first+10*k)) (Array.mkEmpty count) = .ok fixups ∧
      PeLink.alignment flags = .ok a ∧
      s = { «name» := title, flags := PeLink.withoutAlign flags, align := a, size := if PeLink.hasFlag flags 0x80 then max raw extent else raw, data := d, fixups, comdat := none } := by
    split at lean <;> rename_i stored <;> simp only [CoreLink.bind_ok,PeLink.pure_ok,CoreLink.require_ok] at lean <;>
      obtain ⟨d,hd,extent,he,⟨first,count⟩,hr,_,room,fixups,hx,a,ha,rfl⟩ := lean <;>
      refine ⟨d,extent,first,count,fixups,a,?_,he,hr,?_,hx,ha,rfl⟩
    · rw [ite_eq_left stored]; exact hd ▸ rfl
    · simpa using room
    · rw [ite_eq_right stored]; exact hd
    · simpa using room
  obtain ⟨d,extent,first,count,fixups,a,hd,he,hr',room,hx,ha,rfl⟩ := parts
  have ev := (PeLink.field_ok he).2
  subst fv; subst rv; subst sv
  rw [LinkBytes.bytes_size] at room
  obtain ⟨u,run,uv⟩ := data_exact is at_ hd
  obtain ⟨it,rs,found,yields,len,recs⟩ := relocs_exact is here at_ hr' room
  refine ⟨⟨t,named,same _ _ at_.title ht⟩,by rw [at_.flags],by rw [at_.flags]; exact align_exact ha,?_,⟨u,run,uv.symm⟩,it,rs,found,yields,?_⟩
  · rw [at_.flags,at_.size,at_.extent,← ev]
  · have : (Array.range count).foldlM (fun done k => PeLink.addFixup (bytes data.val) h.machine done (first+10*k)) (Array.mkEmpty count) =
        (List.range' 0 rs.length).foldlM (fun done k => PeLink.addFixup (bytes data.val) h.machine done (first+10*k)) #[] := by
      rw [← Array.foldlM_toList,Array.toList_range,len,List.range_eq_range']; rfl
    rw [← hx,this]
    refine (fold_exact h.machine rs 0 #[] fun k r hk => ?_).symm
    have lt := (List.getElem?_eq_some_iff.mp hk).1
    rw [Nat.zero_add]
    exact ⟨recs k r hk,by rcases room with z | ⟨_,le⟩ <;> omega⟩

/-- An object as Bald has it, with its rows and the headers of the sections that symbols declare. -/
structure Object (data : Slice Std.U8) (obj : CoffObject) (o : PeLink.ObjectFile) (h : PeLink.Header) (rows : Array PeLink.Row)
    (old new : List bald_coff_types.SectionHeader) : Prop where
  data_ : obj.data = data
  machine : (if obj.header.machine.val = 0 then .ok none else some <$> PeLink.machineOf obj.header.machine.val) = Except.ok (ε := String) o.machine
  /-- The rows of the file, which are the symbols of the Lean linker. -/
  reads : o.Reads (bytes data.val) h rows
  symbols : Known data h rows.toList obj.symbols old new
  /-- What `symbol_index` lists of them. -/
  index : ∀ x, CoffObject.symbol_index obj = ok x → CoffIndex.Lists (CoffLoop.named data h) rows.toList (CoffTable.shown x)
  /-- `symbol_name` gives the name of each symbol. -/
  names : ∀ r ∈ rows, ∀ i : Std.Usize, i.val = r.place → ∃ t v, bald_coff_index.symbols.Symbols.at obj.symbols i = ok t ∧ CoffObject.symbol_name obj t = ok v ∧ r.name = text v.val
  /-- What `@feat.00` says, or zero. -/
  features : ∀ v, CoffObject.features obj = ok v → v.val = o.features
  headers : Sections.list obj.sections = old ++ new
  count : old.length = h.sections
  /-- Bald's list of COMDAT definitions, which it makes again later if a symbol declares a section. -/
  comdats : (∀ r ∈ rows, r.declares = false) → ∃ defs, obj.symbols.comdats = some defs ∧
    defs.val.map CoffComdats.seen = CoffGroups.entries data h (fun i => (old[i]?.map CoffLoop.comdat).getD false) rows.toList
  /-- What it finds then, and would find in any object. -/
  again : ∀ defs, CoffObject.comdat_definitions obj = ok defs →
    defs.val.map CoffComdats.seen = CoffGroups.entries data h (fun i => (old[i]?.map CoffLoop.comdat).getD false) rows.toList
  /-- It has the group of each section, if its definition is at the start of the section and has no type. `Says` says what the entry has of it. -/
  groups : ∀ i t c, i < h.sections → o.sections[i]? = some t → t.comdat = some c → ∃ r ∈ rows.toList, r.Defines i ∧ (∀ q ∈ rows.toList, q.Defines i → r.place ≤ q.place) ∧
    (r.value = 0 → r.type = 0 → ∃ d ∈ CoffGroups.entries data h (fun i => (old[i]?.map CoffLoop.comdat).getD false) rows.toList, CoffGroups.Says rows.toList i d c)
  /-- What Bald reads of a symbol as a weak one. -/
  weaks : ∀ (k : Nat) (r : PeLink.Row) (s : PeLink.Symbol) (i : bald_coff_types.SymbolId), rows[k]? = some r → o.symbols[k]? = some s → i.val = r.place →
    match s.weak with
    | none => CoffObject.weak_external obj i = ok none
    | some w => ∃ a b q, CoffObject.weak_external obj i = ok (some (a,b)) ∧ rows[w.fallback]? = some q ∧ a.val = q.place ∧ b.val = w.search
  sections : ∀ i : Std.Usize, i.val < h.sections → ∃ x s t, old[i.val]? = some x ∧ Section obj h i x s ∧
    o.sections[i.val]? = some t ∧ PeLink.Renumbered rows s t
  /-- A declared section. -/
  declared_ : ∀ (i : Std.Usize) (j : Nat) (r : PeLink.Row), i.val = h.sections+j → (rows.toList.filter PeLink.Row.declares)[j]? = some r →
    ∃ x, new[j]? = some x ∧ Empty x ∧ PeLink.withoutAlign x.characteristics.val = (PeLink.declared r).flags ∧
      alignOf x.characteristics.val = (PeLink.declared r).align ∧
      ∃ t, CoffObject.section_name_at obj i = ok t ∧ (PeLink.declared r).name = text t.val

private theorem flag_kept (n : Nat) : PeLink.hasFlag (PeLink.withoutAlign n) 0x1000 = PeLink.hasFlag n 0x1000 := by
  have (n : Nat) : PeLink.hasFlag n 0x1000 = decide (n/2^12%2 = 1) := by
    unfold PeLink.hasFlag
    rw [show (0x1000 : Nat) = 2^12 from rfl,Nat.and_two_pow,Nat.testBit_eq_decide_div_mod_eq]
    generalize decide (n/2^12%2 = 1) = d
    cases d <;> rfl
  rw [this,this]
  unfold PeLink.withoutAlign
  congr 2
  omega

private theorem comdat_flag {x : bald_coff_types.SectionHeader} : CoffLoop.comdat x = PeLink.hasFlag x.characteristics.val 0x1000 := by
  unfold CoffLoop.comdat PeLink.hasFlag
  rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne]
  have : (x.characteristics &&& bald_coff_types.IMAGE_SCN_LNK_COMDAT).val = x.characteristics.val &&& 0x1000 := by
    rw [UScalar.val_and]; simp [bald_coff_types.IMAGE_SCN_LNK_COMDAT]
  rw [← this]
  exact not_congr ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩

private theorem few_rows {b : ByteArray} {h : PeLink.Header} : ∀ {rows : List PeLink.Row} {place : Nat}, PeLink.Chain b h place rows → place ≤ h.rows → rows.length+place ≤ h.rows
  | [], _, _, le => by simpa using le
  | r :: rows, place, ⟨_,_,_,room,rest⟩, _ => by
    have := few_rows rest (by omega)
    rw [List.length_cons]; omega

/-- A symbol is in a section of the file. -/
private theorem sects {b : ByteArray} {o : PeLink.ObjectFile} {h : PeLink.Header} {rows : Array PeLink.Row} (reads : o.Reads b h rows) :
    ∀ r ∈ rows.toList, r.sect ≤ h.sections := by
  intro r hr
  obtain ⟨k,hk⟩ := List.getElem?_of_mem hr
  obtain ⟨s,_,d⟩ := reads.symbols k r (by simpa using hk)
  obtain ⟨slot,loc⟩ := d.location
  unfold PeLink.locate at loc
  split at loc
  · rename_i yes
    have : r.sect = 0 := by simp [PeLink.Row.declares] at yes; exact yes.2
    omega
  · split at loc
    · split at loc
      · assumption
      · cases loc
    · omega

/-- What is known after the symbols, before `finish`. -/
theorem decoded {name_ path : String} {data : Slice Std.U8} {p q : ParsedHeaders} {syms} {o : PeLink.ObjectFile}
    (small : data.val.length < 2^32) (headers : ParsedHeaders.read name_ data = ok (.Ok p)) (symbols : ParsedHeaders.decode_symbols p = ok (.Ok syms,q))
    (lean : PeLink.readObject path (bytes data.val) = .ok o) :
    ∃ h rows first f, o.Reads (bytes data.val) h rows ∧
      (∀ i t, i < h.sections → o.sections[i]? = some t → PeLink.Noted (bytes data.val) h rows t.flags i rows.size t.comdat) ∧
      CoffHeader.Same h p.header first f ∧ CoffDecode.Headers data h p ∧
      (∀ i x, (Sections.list p.sections)[i]? = some x → At data (h.first+40*i) x) ∧
      ∃ s n q' new, (syms = (s,n) ∧ q = { p with sections := q' }) ∧ Sections.list q' = Sections.list p.sections ++ new ∧
        Known data h rows.toList s (Sections.list p.sections) new := by
  obtain ⟨h,rows,reads,grouped⟩ := PeLink.readObject_groups lean
  obtain ⟨first,f,nsec,same,nv,got,rest⟩ := CoffOpen.open_exact headers reads.header
  obtain ⟨count,each⟩ := headers_exact got
  have g := rest (by rw [count,nv])
  obtain ⟨_,_,fits,_,room⟩ := CoffHeader.lean_parts reads.header
  rw [LinkBytes.bytes_size] at fits room
  have pos : h.rows*18 ≤ h.rows*h.width := Nat.mul_le_mul_left _ (by rcases g.width with w | w <;> omega)
  have few : h.sections+h.rows < 2^31 := by omega
  obtain ⟨s,n,q',new,run,cl,known⟩ := symbols_exact g reads.chain (sects reads) (by omega) few
  refine ⟨h,rows,first,f,reads,grouped,same,g,fun i x hx => same.first_ ▸ each i x hx,s,n,q',new,by simpa using symbols.symm.trans run,cl,known⟩

/-- The Lean linker refuses a declared section whose name starts with a slash. -/
private theorem no_slash {b : ByteArray} {o : PeLink.ObjectFile} {h : PeLink.Header} {rows : Array PeLink.Row} (reads : o.Reads b h rows) {r : PeLink.Row} (hr : r ∈ rows.toList)
    (yes : r.declares = true) {x : bald_coff_types.SectionHeader} (dx : Declared r x) : x.name.val[0]? ≠ some 47#u8 := by
  intro slash
  obtain ⟨k,hk⟩ := List.getElem?_of_mem hr
  obtain ⟨s,_,d⟩ := reads.symbols k r (by simpa using hk)
  obtain ⟨slot,loc⟩ := d.location
  unfold PeLink.locate at loc
  rw [ite_eq_left yes] at loc
  split at loc
  · cases loc
  · rename_i no
    refine no ?_
    have title := dx.title
    obtain ⟨tail,is⟩ : ∃ tail, x.name.val = 47#u8 :: tail := by
      cases e : x.name.val with
      | nil => rw [e] at slash; simp at slash
      | cons a t => rw [e] at slash; exact ⟨t,by simpa using slash⟩
    have same := congrArg (fun s : String => s.toList.head?) title
    simp only [PeLink.declared,String.toList_ofList,List.head?_take] at same
    rw [is] at same
    have slash : Char.ofNat (LinkBytes.raw 47#u8).toNat = '/' := by decide
    simpa [cut,text,CoreLink.spell,CoreLink.ofLetters,bytes,slash] using same.symm

private theorem row_at {b : ByteArray} {h : PeLink.Header} : ∀ {rows : List PeLink.Row} {place : Nat}, PeLink.Chain b h place rows → ∀ r ∈ rows, PeLink.rowAt b h r.place = .ok r
  | x :: rows, place, ⟨_,read,is,_,rest⟩, r, hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [is]; exact read
    · exact row_at rest r hr

/-- **If both linkers accept an object of less than 4 GiB, they read the same.** -/
theorem object_exact {name_ path : String} {data : Slice Std.U8} {p q : ParsedHeaders} {syms} {obj : CoffObject} {o : PeLink.ObjectFile}
    (small : data.val.length < 2^32) (headers : ParsedHeaders.read name_ data = ok (.Ok p)) (symbols : ParsedHeaders.decode_symbols p = ok (.Ok syms,q))
    (finish_ : ParsedHeaders.finish q syms = ok (.Ok obj)) (lean : PeLink.readObject path (bytes data.val) = .ok o) :
    ∃ h rows old new, Object data obj o h rows old new := by
  obtain ⟨h,rows,first,f,reads,grouped,same,g,each,s,n,q',new,⟨rfl,rfl⟩,cl,known⟩ := decoded small headers symbols lean
  obtain ⟨_,_,fits,_,room⟩ := CoffHeader.lean_parts reads.header
  rw [LinkBytes.bytes_size] at fits room
  have pos : h.rows*18 ≤ h.rows*h.width := Nat.mul_le_mul_left _ (by rcases g.width with w | w <;> omega)
  have few : h.sections+h.rows < 2^31 := by omega
  have newlen : new.length ≤ h.rows := by
    rw [known.count]
    exact (List.length_filter_le _ _).trans (by have := few_rows reads.chain (Nat.zero_le _); omega)
  have total : (Sections.list q').length < 2^31 := by rw [cl,List.length_append,g.sections]; omega
  obtain ⟨d,sections_,symbols_,header_,records_,format_,offset_,f,kept,good⟩ := CoffNamed.finish_exact (p := { p with sections := q' }) g.data_ g.strings g.window total finish_
  have sections_ : obj.sections = q' := sections_
  have symbols_ : obj.symbols = s := symbols_
  have oldlen := g.sections
  refine ⟨h,rows,Sections.list p.sections,new,?_⟩
  have noted : rows.toList.foldl (CoffComdats.track data h fun i => ((Sections.list p.sections)[i]?.map CoffLoop.comdat).getD false) [] =
      CoffGroups.entries data h (fun i => ((Sections.list p.sections)[i]?.map CoffLoop.comdat).getD false) rows.toList := by
    rw [CoffGroups.all_entries reads.chain (by simp)]
    cases rows.toList with
    | nil => rfl
    | cons r _ => simp [CoffGroups.follow,CoffComdats.touch]
  have read_at (r : PeLink.Row) (hr : r ∈ rows.toList) : PeLink.rowAt (bytes data.val) h r.place = .ok r ∧ h.row r.place+8 ≤ data.val.length := by
    refine ⟨row_at reads.chain r hr,?_⟩
    have := row_inside reads.chain r hr
    have fits : r.place*h.width+h.width ≤ h.rows*h.width := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have := g.room
    have wide : 18 ≤ h.width := by rcases g.width with w | w <;> omega
    unfold PeLink.Header.row; omega
  have called (r : PeLink.Row) (hr : r ∈ rows.toList) (i : Std.Usize) (is : i.val = r.place) : ∃ t v, bald_coff_index.symbols.Symbols.at obj.symbols i = ok t ∧
      (r.declares = false → t.value.val = r.value) ∧ CoffObject.symbol_name obj t = ok v ∧ r.name = text v.val := by
    have name_ {t : bald_coff_types.Symbol} (raw : t.name_raw.val = Stub.field data.val (h.row r.place) 8) (at_ : t.at.val = h.row r.place) :=
      CoffSpelled.symbol_name_exact d (by rw [offset_]; exact g.start) raw at_ (read_at r hr).1 (read_at r hr).2
    rw [symbols_]
    cases kind : r.declares with
    | false =>
      obtain ⟨t,run,same⟩ := known.plain r hr kind i is
      obtain ⟨v,named,all⟩ := name_ same.text same.place_
      exact ⟨t,v,run,fun _ => same.value,named,all⟩
    | true =>
      obtain ⟨j,hj⟩ := List.getElem?_of_mem (List.mem_filter.mpr ⟨hr,kind⟩)
      obtain ⟨⟨t,run,u,m,same,moved,_⟩,_⟩ := known.declares j r hj i is
      obtain ⟨v,named,all⟩ := name_ (t := t) (by rw [moved]; exact same.text) (by rw [moved]; exact same.place_)
      exact ⟨t,v,run,by simp,named,all⟩
  have listed (x) (run : CoffObject.symbol_index obj = ok x) : CoffIndex.Lists (CoffLoop.named data h) rows.toList (CoffTable.shown x) := by
    unfold CoffObject.symbol_index at run; rw [symbols_] at run; exact CoffTable.index_lists known reads.chain (by omega) x run
  refine { data_ := d, machine := ?_, reads, symbols := by rw [symbols_]; exact known, names := ?_, features := ?_, index := listed, headers := by rw [sections_,cl], count := g.sections, comdats := ?_, again := ?_, groups := ?_, weaks := ?_, sections := ?_, declared_ := ?_ }
  · rw [show obj.header = p.header from header_,reads.machine]; exact same.machine
  · intro r hr i is
    obtain ⟨t,v,run,_,named,all⟩ := called r (Array.mem_toList_iff.mpr hr) i is
    exact ⟨t,v,run,named,all⟩
  · intro v run
    obtain ⟨x,made⟩ : ∃ x, CoffObject.symbol_index obj = ok x := by
      unfold CoffObject.features at run
      obtain ⟨x,made,_⟩ := PartialLoop.bound run
      exact ⟨x,made⟩
    obtain ⟨w,ran,all⟩ := CoffFeatures.features_exact made (listed x made) read_at fun r hr absolute i is => by
      obtain ⟨t,v,run,value,named,all⟩ := called r hr i is
      exact ⟨t,v,run,value (by simp [PeLink.Row.declares,absolute]),named,all⟩
    have : v = w := by simpa using run.symm.trans ran
    rw [this,all,reads.features,← Array.foldl_toList]; rfl
  · intro none_
    obtain ⟨defs,is,all⟩ := known.comdats fun r hr => none_ r (Array.mem_toList_iff.mp hr)
    refine ⟨defs,by rw [symbols_]; exact is,?_⟩
    rw [all,noted]
  · intro defs run
    have := CoffAgain.definitions_exact (obj := obj) (by rw [symbols_]; exact known) reads.chain (by rw [sections_,cl]) g.sections (sects reads) g.width
      (by rw [format_]; exact g.format) (by rw [records_]; exact g.records) g.room (by omega) (by omega) defs run
    rw [this,noted]
  · intro i t c lt ht hc
    have := grouped i t lt ht
    rw [hc] at this
    obtain ⟨u,t',hu,ht',ren⟩ := reads.sections i lt
    cases Option.some.inj (ht.symm.trans ht')
    obtain ⟨x,hx⟩ : ∃ x, (Sections.list p.sections)[i]? = some x := ⟨_,List.getElem?_eq_getElem (by have := g.sections; omega)⟩
    have yes := this.1
    rw [show t.flags = u.flags by rw [ren.same],(PeLink.sectionAt_data hu).1] at yes
    have at_ := each i x hx
    rw [← at_.flags,flag_kept] at yes
    refine CoffGroups.group_exact reads.chain (by rw [hx]; exact comdat_flag.trans yes) (by simpa using this.2)
  · intro k r s' i hr hs is
    have mem : r ∈ rows.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hr)
    have at_ : ∃ t, (∀ j : Std.Usize, j.val = i.val → bald_coff_index.symbols.Symbols.at obj.symbols j = ok t) ∧ t.storage_class.val = r.storage ∧ t.aux_count.val = r.aux := by
      obtain ⟨j,ji⟩ : ∃ j : Std.Usize, j.val = i.val := ⟨UScalar.cast .Usize i,by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le i.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))⟩
      have one (j' : Std.Usize) (e : j'.val = i.val) : j' = j := UScalar.eq_of_val_eq (e.trans ji.symm)
      rw [symbols_]
      cases kind : r.declares with
      | false =>
        obtain ⟨t,run,rt⟩ := known.plain r mem kind j (ji.trans is)
        exact ⟨t,fun j' e => by rw [one j' e]; exact run,rt.storage,rt.aux⟩
      | true =>
        obtain ⟨m,hm⟩ := List.getElem?_of_mem (List.mem_filter.mpr ⟨mem,kind⟩)
        obtain ⟨⟨t,run,u,n,ru,tu,_⟩,_⟩ := known.declares m r hm j (ji.trans is)
        exact ⟨t,fun j' e => by rw [one j' e]; exact run,by rw [tu]; exact ru.storage,by rw [tu]; exact ru.aux⟩
    obtain ⟨t,at_,storage,aux⟩ := at_
    have inside : r.place+r.aux < h.rows := row_inside reads.chain r mem
    have weak := CoffWeak.weak_exact (obj := obj) g.width (by rw [format_]; exact g.format) (by rw [records_]; exact g.records) g.room (by omega) i (by omega)
      (by rw [symbols_]; exact known.len) at_
    rw [storage,aux,is] at weak
    rcases PeLink.readObject_weak lean reads hr hs with ⟨no,none_⟩ | ⟨yes,some_,w,q,sw,hq,place,search⟩
    · rw [none_]; exact weak.1 no
    · obtain ⟨a,b,run,av,bv⟩ := weak.2 yes (by omega) (by omega)
      rw [sw]
      exact ⟨a,b,q,run,hq,by rw [av,place],by rw [bv,search]⟩
  · intro i lt
    obtain ⟨x,hx⟩ : ∃ x, (Sections.list p.sections)[i.val]? = some x := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨u,t,hu,ht,ren⟩ := reads.sections i.val lt
    have here : (Sections.list q')[i.val]? = some x := by rw [cl,List.getElem?_append_left (by omega)]; exact hx
    have at_ := each i.val x hx
    exact ⟨x,u,t,hx,section_exact d kept rfl (by rw [sections_]; exact here) (good _ _ here) at_ hu,ht,ren⟩
  · intro i j r ij hr
    have lt := (List.getElem?_eq_some_iff.mp hr).1
    obtain ⟨w,le⟩ : ∃ w : Std.Usize, w.val = r.place := by
      have mem := (List.mem_filter.mp (List.mem_of_getElem? hr)).1
      obtain ⟨k,hk⟩ := List.getElem?_of_mem mem
      have inside : r.place < h.rows := by
        have : ∀ (l : List PeLink.Row) (place : Nat), PeLink.Chain (bytes data.val) h place l → ∀ x ∈ l, x.place < h.rows := by
          intro l
          induction l with
          | nil => intro _ _ x hx; cases hx
          | cons y l ih =>
            rintro place ⟨lt,_,is,_,rest⟩ x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · omega
            · exact ih _ rest x hx
        exact this _ _ reads.chain r mem
      exact ⟨Usize.ofNatCore r.place (by scalar_tac),by simp⟩
    obtain ⟨_,x,hx,dx⟩ := known.declares j r hr w le
    refine ⟨x,hx,dx.empty,dx.flags,dx.align,?_⟩
    have no := no_slash reads (List.mem_filter.mp (List.mem_of_getElem? hr)).1 (List.mem_filter.mp (List.mem_of_getElem? hr)).2 dx
    have here : (Sections.list q')[i.val]? = some x := by rw [cl,List.getElem?_append_right (by omega),oldlen,ij,Nat.add_sub_cancel_left]; exact hx
    obtain ⟨t,run,tv,_⟩ := CoffNamed.name_exact d kept i (by rw [sections_]; exact here) (good _ _ here)
    exact ⟨t,run,by rw [tv no]; exact dx.title.symm⟩

#print axioms section_exact
#print axioms object_exact
end CoffReads
