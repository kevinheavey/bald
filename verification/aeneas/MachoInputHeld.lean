import MachoInputPointers
import MachoInputTables

/-! What an object of Bald stands for in the words of the Lean linker, section after section. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input LinkBytes ParseRun ControlFlow
open Stub (field unsigned)
open bald_macho_types (Nlist64 RelocationInfo Section64)
open MachoLink.Bald (Held SameSection joined debug)
namespace MachoInput
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-- The contents that Bald uses for a section: those with cleared pointers, or else those in the file. -/
def contents (d : List Std.U8) (s : MachoSection) : ByteArray :=
  match s.extras.bind (·.rewritten) with
  | some w => bytes w.val
  | none => if MachoLink.Read.zeroFilled s.flags.val then .empty else bytes (field d s.offset.val s.size.val)

def sectionOf (d : List Std.U8) (s : MachoSection) : MachoLink.Section where
  segment := nameOf s.segname
  «name» := nameOf s.sectname
  flags := s.flags.val
  align := 2^s.align_pow2.val
  address := s.addr.val
  size := s.size.val
  data := contents d s
  fixups := #[]
  reserved1 := 0
  reserved2 := 0

/-- A section's contents are in the file. -/
def Inside (d : List Std.U8) (s : MachoSection) : Prop := MachoLink.Read.zeroFilled s.flags.val = true ∨ s.offset.val + s.size.val ≤ d.length

/-- What the parser makes sure of for a section. -/
structure Orderly (d : List Std.U8) (s : MachoSection) : Prop where
  inside : Inside d s
  own : ∀ w, s.extras.bind (·.rewritten) = some w → MachoLink.Read.zeroFilled s.flags.val = false ∧ w.val.length = s.size.val
  plain : ∀ e, s.extras = some e → e.reloc_values.val = []
  low : ∀ r ∈ s.relocs.val, 0 ≤ r.r_address.val
  names : (∃ b, Padded b s.segname.val) ∧ ∃ b, Padded b s.sectname.val
  /-- Only sections of pointers have contents of their own. -/
  strings : s.flags.val % 256 = 2 → s.extras.bind (·.rewritten) = none

/-- A name of the string table. Position zero is the empty name. -/
def textAt (strings : List Std.U8) (p : Nat) : String := if p = 0 then "" else named (strings.drop p)

def rowOf (strings : List Std.U8) (y : Nlist64) : MachoLink.Read.Row where
  «name» := textAt strings y.n_strx.val
  type := y.n_type.val
  sect := y.n_sect.val
  desc := y.n_desc.val
  value := y.n_value.val
  other := if y.n_type.val &&& 0xee = 0xa then some (textAt strings y.n_value.val) else none

/-- **Bald's object in plain types.** -/
def held (o : MachoObject) : Held where
  arch := (MachoLink.Read.archOf o.cputype.bv.toNat o.cpusubtype.bv.toNat).getD .arm64
  atoms := o.flags.val &&& 0x2000 != 0
  sections := o.sections.val.map (sectionOf o.data.val)
  records := o.sections.val.map fun s => s.relocs.val.map recordOf
  rows := o.symbols.val.map (rowOf (field o.data.val o.strtab_off.val o.strtab_len.val))

theorem slice_bytes {l : List Std.U8} {p n : Nat} {x} (h : CoreLink.slice (bytes l) p n = .ok x) : p+n ≤ l.length ∧ x = bytes (field l p n) := by
  unfold CoreLink.slice at h
  split at h
  · rename_i fits
    cases h
    exact ⟨by simpa using fits,LinkFields.bytes_extract _ _ _⟩
  · cases h

theorem records_same {d : List Std.U8} {start count : Nat} {v : List RelocationInfo} (rows : Records d start count v) {table raws}
    (cut : CoreLink.slice (bytes d) start (8*count) = .ok table) (lean : (Array.range count).mapM (fun i => MachoLink.Read.readRaw table (8*i)) = .ok raws) :
    raws.toList = (v.map recordOf).map MachoLink.Bald.raw ∧ ∀ x ∈ v, 0 ≤ x.r_address.val := by
  obtain ⟨fits,rfl⟩ := slice_bytes cut
  obtain ⟨_,count_,row⟩ := rows
  obtain ⟨long,each⟩ := MachoLink.Bald.array_mapM_ok lean
  have one (k : Nat) (x : RelocationInfo) (h : v[k]? = some x) : raws[k]? = some (MachoLink.Bald.raw (recordOf x)) ∧ 0 ≤ x.r_address.val := by
    have lt : k < count := by rw [← count_]; exact (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨y,there,run⟩ := each k k (by simp [lt])
    obtain ⟨address,info⟩ := row k x h
    have e1 : num (field d start (8*count)) (8*k) 4 = num (field d (start+8*k) 8) 0 4 := by
      rw [num_part _ _ _ _ _ (by omega),num_part _ _ _ _ _ (by omega)]; rfl
    have e2 : num (field d start (8*count)) (8*k+4) 4 = num (field d (start+8*k) 8) 4 4 := by
      rw [num_part _ _ _ _ _ (by omega),num_part _ _ _ _ _ (by omega)]; congr 1
    unfold MachoLink.Read.readRaw at run
    obtain ⟨a,ha,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨_,small,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨i,hi,run⟩ := CoreLink.bind_ok.mp run
    have small : a < 2^31 := by simpa using CoreLink.require_ok.mp small
    have ha := field_num ha
    have hi := field_num hi
    rw [e1,← address] at ha
    rw [e2,← info] at hi
    cases run
    have value : x.r_address.val = a := by
      have small : x.r_address.bv.toNat < 2^31 := by rw [← ha]; exact small
      rw [ha,IScalar.val,BitVec.toInt_eq_toNat_of_lt (by show 2 * x.r_address.bv.toNat < 2^32; omega)]
    refine ⟨?_,by omega⟩
    rw [there,hi]
    simp only [MachoLink.Bald.raw,recordOf,value,Int.toNat_natCast,Nat.testBit_eq_decide_div_mod_eq]
    rfl
  refine ⟨List.ext_getElem? fun k => ?_,fun x m => ?_⟩
  · cases e : v[k]? with
    | some x => simp [(one k x e).1,e]
    | none =>
      have := List.getElem?_eq_none_iff.mp e
      have long : raws.size = count := by simpa using long
      rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simp; omega)]
  · obtain ⟨k,h⟩ := List.mem_iff_getElem?.mp m
    exact (one k x h).2

/-- The header's part of a section. -/
theorem header_same {d head : List Std.U8} {sc : Section64} {s : MachoSection} (is : SectionOf head sc) (long : head.length = 80) (pushed : Pushed d sc s) {p start count}
    (lean : MachoLink.Read.readSection (bytes d) (bytes head) = .ok (p,start,count)) :
    SameSection (sectionOf d s) p ∧ start = sc.reloff.val ∧ count = sc.nreloc.val ∧ p.reserved1 = sc.reserved1.val ∧
      (MachoLink.Read.zeroFilled p.flags = false → s.offset.val + s.size.val ≤ d.length ∧ p.data = bytes (field d s.offset.val s.size.val)) ∧ p.data = contents d s := by
  unfold MachoLink.Read.readSection at lean
  obtain ⟨size,h1,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨power,h2,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨_,_,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨flags,h3,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨data,h4,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨address,h5,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨r1,h6,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨r2,_,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨start_,h7,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨count_,h8,lean⟩ := CoreLink.bind_ok.mp lean
  have lean := Except.ok.inj lean
  simp only [Prod.mk.injEq] at lean
  obtain ⟨rfl,rfl,rfl⟩ := lean
  have h1 := (field_num h1).trans is.size.symm
  have h2 := (field_num h2).trans is.align.symm
  have h3 := (field_num h3).trans is.flags.symm
  have h5 := (field_num h5).trans is.addr.symm
  have h6 := (field_num h6).trans is.reserved1.symm
  have h7 := (field_num h7).trans is.reloff.symm
  have h8 := (field_num h8).trans is.nreloc.symm
  subst h1 h2 h3 h5 h6 h7 h8
  have name0 := short_name head 0 (by omega)
  have name1 := short_name head 16 (by omega)
  rw [← is.sectname,← pushed.sectname] at name0
  rw [← is.segname,← pushed.segname] at name1
  have inside : MachoLink.Read.zeroFilled sc.flags.val = false → s.offset.val + s.size.val ≤ d.length ∧ data = bytes (field d s.offset.val s.size.val) := by
    intro full
    unfold MachoLink.Read.sectionData at h4
    rw [ite_eq_right (by simp [full])] at h4
    obtain ⟨start,h9,h4⟩ := CoreLink.bind_ok.mp h4
    have h9 := (field_num h9).trans is.offset.symm
    subst h9
    rw [pushed.offset,pushed.size]
    exact slice_bytes h4
  have stored : data = contents d s := by
    simp only [contents,pushed.extras,Option.bind_none,pushed.flags]
    cases e : MachoLink.Read.zeroFilled sc.flags.val with
    | false => rw [(inside e).2]; rfl
    | true =>
      unfold MachoLink.Read.sectionData at h4
      rw [ite_eq_left e] at h4
      cases h4; rfl
  refine ⟨⟨name1,name0,by rw [sectionOf,pushed.flags],by rw [sectionOf,pushed.addr],by rw [sectionOf,pushed.size],fun _ => stored,?_,?_⟩,rfl,rfl,rfl,inside,stored⟩
  · simp only [sectionOf,pushed.align]
    refine Nat.pow_dvd_pow 2 ?_
    split_ifs <;> omega
  · intro no
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
    simp only [sectionOf,pushed.align,no,ite_false]

/-- **A section of Bald is the Lean linker's,** with the relocations that both add. -/
theorem section_ok (pods : Pods σ) {d head : List Std.U8} {sc : Section64} {s s' : MachoSection} {o : bald_macho_indirect_slots.Object} (is : SectionOf head sc) (long : head.length = 80)
    (pushed : Pushed d sc s) (slotted : Slotted σ o sc.reserved1 s s') {q p : MachoLink.Section} {start count} (first : MachoLink.Read.readSection (bytes d) (bytes head) = .ok (q,start,count))
    {arch} {bare : Array MachoLink.Section} {numbers table} (lean : MachoLink.readFixups arch (bytes d) bare numbers table q start count = .ok p)
    (file : o.data.val = d) (wide : o.is32 = false) (listed : o.indirect.1.val + 4*o.indirect.2.val ≤ d.length) (table_ : table = bytes (field d o.indirect.1.val (4*o.indirect.2.val)))
    (places : (bare.map fun s => (s.address,s.size)).toList = o.ranges.val.map fun x => (x.1.val,x.2.val)) (rows : numbers.size = o.symbol_count.val) :
    SameSection (sectionOf d s') p ∧ (¬debug p → joined arch (·.target bare.size numbers) none ((s'.relocs.val.map recordOf).map MachoLink.Bald.raw) = .ok p.fixups.toList) := by
  obtain ⟨same_,rfl,rfl,reserved,full,stored⟩ := header_same is long pushed first
  unfold MachoLink.readFixups at lean
  obtain ⟨table1,cut,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨raws,read,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨fixups,fold,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨_,_,lean⟩ := CoreLink.bind_ok.mp lean
  have shape := MachoLink.Bald.slots_shape lean
  -- Before pointers of the indirect symbol table are added.
  have before : ¬debug p → (∀ x ∈ s.relocs.val, 0 ≤ x.r_address.val) ∧
      joined arch (·.target bare.size numbers) none ((s.relocs.val.map recordOf).map MachoLink.Bald.raw) = .ok fixups.toList := by
    intro used
    rcases pushed.relocs with ⟨dwarf,_⟩ | records
    · refine (used ?_).elim
      rw [debug,shape]
      exact same_.segment.trans (pushed.segname.trans dwarf)
    · obtain ⟨list,plain⟩ := records_same records cut read
      exact ⟨plain,list ▸ MachoLink.Bald.fold_joined fold⟩
  have q_flags : q.flags = s.flags.val := same_.flags
  have q_size : q.size = s.size.val := same_.size
  -- All but the contents.
  have rest {t : MachoSection} (e1 : t.segname = s.segname) (e2 : t.sectname = s.sectname) (e3 : t.flags = s.flags) (e4 : t.addr = s.addr) (e5 : t.size = s.size)
      (e6 : t.align_pow2 = s.align_pow2) (data : ¬(debug p ∧ [6,7,0x14].contains (p.flags % 256)) → p.data = contents d t) : SameSection (sectionOf d t) p := by
    have f1 : p.segment = q.segment := by rw [shape]
    have f2 : p.name = q.name := by rw [shape]
    have f3 : p.flags = q.flags := by rw [shape]
    have f4 : p.address = q.address := by rw [shape]
    have f5 : p.size = q.size := by rw [shape]
    have f6 : p.align = q.align := by rw [shape]
    refine ⟨by rw [f1,same_.segment,sectionOf,sectionOf,e1],by rw [f2,same_.name,sectionOf,sectionOf,e2],by rw [f3,same_.flags,sectionOf,sectionOf,e3],
      by rw [f4,same_.address,sectionOf,sectionOf,e4],by rw [f5,same_.size,sectionOf,sectionOf,e5],data,?_,?_⟩
    · rw [f6]; simpa only [sectionOf,e6] using same_.align
    · rw [f3,f6]; simpa only [sectionOf,e6] using same_.exact
  have p_flags : p.flags = s.flags.val := by rw [shape]; exact q_flags
  rcases slotted with ⟨rfl,nothing⟩ | ⟨some_,kind,sc',r,relocs,back,f1,f2,f3,f4,run,extras,rfl,none_,some'⟩
  · by_cases kind : pointers s'.flags.val = true
    · have empty : s'.size.val = 0 := by
        rcases nothing with e | e
        · exact e
        · rw [kind] at e; cases e
      have go : ¬debug p → p.data = contents d s' ∧ joined arch (·.target bare.size numbers) none ((s'.relocs.val.map recordOf).map MachoLink.Bald.raw) = .ok p.fixups.toList := by
        intro used
        have same2 := MachoLink.Bald.slots_same (found := []) (by rw [← kind,pointers]; dsimp only; rw [q_flags]) lean (before used).2 (by dsimp only; rw [q_size,empty]; rfl)
          (fun i x t h => by simp at h)
        refine ⟨by rw [same2.2.2.1]; exact stored,?_⟩
        have := same2.2.1
        simpa [MachoLink.Bald.replacedOf,MachoLink.Bald.recordsOf] using this
      refine ⟨rest rfl rfl rfl rfl rfl rfl fun used => (go fun yes => used ⟨yes,?_⟩).1,fun used => (go used).2⟩
      rw [p_flags]; exact kind
    · have other : [6,7,0x14].contains (q.flags % 256) = false := by rw [q_flags]; simpa [pointers] using kind
      have e := MachoLink.Bald.slots_other lean other
      refine ⟨rest rfl rfl rfl rfl rfl rfl fun _ => by rw [e]; exact stored,fun used => ?_⟩
      rw [(before used).2,e]
  · have flat : MachoLink.Read.zeroFilled q.flags = false := by
      rw [q_flags]
      unfold pointers at kind
      unfold MachoLink.Read.zeroFilled
      generalize s.flags.val % 256 = t at kind
      simp at kind ⊢
      omega
    obtain ⟨room,data_⟩ := full flat
    have go : ¬debug p → p.data = contents d { s with relocs, extras } ∧ joined arch (·.target bare.size numbers) none ((relocs.val.map recordOf).map MachoLink.Bald.raw) = .ok p.fixups.toList := by
      intro used
      have at_ : Pointed o sc' { q with fixups } (bare.map fun s => (s.address,s.size)) table numbers :=
        ⟨wide,by rw [f1]; exact q_flags,by rw [f2]; exact q_size,by rw [f4]; exact reserved,by rw [f2,f3,file]; exact room,by rw [f2,f3,file]; exact data_,by rw [file]; exact listed,
          by rw [file]; exact table_,places,rows⟩
      obtain ⟨_,_,all,_,data⟩ := pointers_ok pods at_ (before used).1 (by rw [← kind,pointers]; dsimp only; rw [q_flags]) (by simpa using (before used).2) run lean
      refine ⟨?_,by simpa using all⟩
      rcases data with ⟨rfl,e⟩ | ⟨w,rfl,e⟩
      · rw [e,none_ rfl]
        refine stored.trans ?_
        simp only [contents,pushed.extras,Option.bind_none]
      · obtain ⟨x,rfl,e',_⟩ := some' w rfl
        rw [e]
        simp only [contents,Option.bind_some,e']
    refine ⟨rest rfl rfl rfl rfl rfl rfl fun used => (go fun yes => used ⟨yes,?_⟩).1,fun used => (go used).2⟩
    rw [p_flags]; exact kind

#print axioms section_ok

theorem cleared_size (l : List Nat) : ∀ (d : ByteArray), (l.foldl MachoLink.Read.clearSlot d).size = d.size := by
  induction l with
  | nil => intro d; rfl
  | cons p l ih => intro d; rw [List.foldl_cons,ih,MachoLink.Bald.clear_size]

theorem orderly_ok {d head : List Std.U8} {sc : Section64} {s s' : MachoSection} {o : bald_macho_indirect_slots.Object} (is : SectionOf head sc) (long : head.length = 80)
    (pushed : Pushed d sc s) (slotted : Slotted σ o sc.reserved1 s s') {q p : MachoLink.Section} {start count} (first : MachoLink.Read.readSection (bytes d) (bytes head) = .ok (q,start,count))
    {arch} {bare : Array MachoLink.Section} {numbers table} (lean : MachoLink.readFixups arch (bytes d) bare numbers table q start count = .ok p)
    (file : o.data.val = d) (wide : o.is32 = false) : Orderly d s' := by
  obtain ⟨same_,rfl,rfl,_,full,_⟩ := header_same is long pushed first
  unfold MachoLink.readFixups at lean
  obtain ⟨table1,cut,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨raws,read,lean⟩ := CoreLink.bind_ok.mp lean
  have low : ∀ x ∈ s.relocs.val, 0 ≤ x.r_address.val := by
    rcases pushed.relocs with ⟨_,none_⟩ | records
    · rw [none_]; simp
    · exact (records_same records cut read).2
  have q_flags : q.flags = s.flags.val := same_.flags
  rw [q_flags] at full
  rcases slotted with ⟨rfl,_⟩ | ⟨_,kind,sc',r,relocs,back,f1,f2,f3,_,run,extras,rfl,none_,some'⟩
  · refine ⟨?_,fun w e => (by rw [pushed.extras] at e; cases e),fun e h => (by rw [pushed.extras] at h; cases h),low,pushed.names,fun _ => by rw [pushed.extras]; rfl⟩
    unfold Inside
    cases z : MachoLink.Read.zeroFilled s'.flags.val with
    | true => exact .inl rfl
    | false => exact .inr (full z).1
  · have flat : MachoLink.Read.zeroFilled s.flags.val = false := by
      unfold pointers at kind
      unfold MachoLink.Read.zeroFilled
      generalize s.flags.val % 256 = t at kind
      simp at kind ⊢
      omega
    obtain ⟨room,_⟩ := full flat
    obtain ⟨own,gone,added,found,_,all,_,_,rows,contents⟩ := synthesize_ok wide (by rw [f2,f3,file]; exact room) run
    refine ⟨.inr room,fun w e => ⟨flat,?_⟩,fun e h => ?_,fun x m => ?_,pushed.names,fun two => by
      unfold pointers at kind
      rw [show s.flags.val % 256 = 2 from two] at kind
      cases kind⟩
    · cases r with
      | none =>
        rw [none_ rfl] at e; cases e
      | some w' =>
        obtain ⟨x,rfl,e',_⟩ := some' w' rfl
        have e : x.rewritten = some w := e
        rw [e'] at e; cases e
        rcases contents with ⟨_,no⟩ | ⟨w1,eq,same2⟩
        · cases no
        · cases eq
          have := congrArg ByteArray.size same2
          rw [cleared_size,bytes_size,bytes_size,file,field_length (by rw [f2,f3]; exact room),f2] at this
          exact this
    · cases r with
      | none =>
        have h : extras = some e := h
        rw [none_ rfl] at h; cases h
      | some w' =>
        obtain ⟨x,rfl,_,e'⟩ := some' w' rfl
        cases h; exact e'
    · have m : x ∈ relocs.val := m
      rw [rows] at m
      rcases List.mem_append.mp m with m | m
      · exact low x (List.mem_filter.mp m).1
      · exact all.places x m

end MachoInput
