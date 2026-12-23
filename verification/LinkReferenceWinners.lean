import LinkResolveCommon
import LinkReferenceDefinitions
import LinkReferenceKernel
import LinkReferenceRuntime

/-! Account for every candidate of a live reference using the physical
input stream, including archive members. Bindings are in extraction
order even if it differs from physical archive order. -/
namespace LinkObjects
open LinkResolve Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096

def Sources (reg arc : List ByteArray) (opt : LinkOptions) (i : Input) : Prop :=
  ∃ os : List Object, i.regular = opt.extra .reference ++ os.take reg.length ∧
    i.archive = os.drop reg.length ∧ os.length = (reg ++ arc).length ∧
    ∀ (n : Nat) (b : ByteArray), (reg ++ arc)[n]? = some b →
      ∃ o f, os[n]? = some o ∧ readInfoAs 8 1 b = .ok f ∧ Tables b f ∧ IndexedDeclarations n b f o ∧
        (o ∈ select i → Declarations n b f o)

theorem decode_sources {reg arc opt i parts absolute}
    (read : decodeWith reg arc opt .reference = .ok (i,parts,absolute)) :
    Sources reg arc opt i := by
  obtain ⟨units,loaded,more⟩ := bind_read read
  obtain ⟨_,mapped,active⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨len,items⟩ := read_slots mapped
  rw [List.indexed_length] at len
  refine ⟨units.map UnitFile.object,?_,?_,by simp [len],?_⟩
  · rw [← assembled.1,unitInput]
  · rw [← assembled.1,unitInput]
  · intro n b member
    have pos : (reg ++ arc).indexed[n]? = some (n,b) := by
      obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp member
      rw [List.getElem?_eq_getElem (by simpa using lt),List.getElem_indexed,eq]
    obtain ⟨u,idx,parsed⟩ := items n _ pos
    obtain ⟨f,md,file,info,obj,_,full,_⟩ := input_facts parsed
    have decl := indexed_declarations info
    refine ⟨u.object,f,by simp [idx],file,tables file,by rw [obj]; exact decl,?_⟩
    intro selected
    rw [assembled.1] at active
    have chosen := active n (List.mem_map.mpr ⟨u.object,selected,by rw [obj,decl.fileSlot]⟩)
    obtain ⟨_,_,same,metadataOk,sameObject,_⟩ := unit_parts (full chosen)
    rw [file] at same
    cases same
    rw [sameObject]
    exact declarations metadataOk

theorem sources {reg arc gc opt j}
    (ok : parseWith reg arc gc opt .reference = .ok j) :
    Sources reg arc opt j.source.input := by
  obtain ⟨parts,read⟩ := (parsed_plan ok).inputs
  exact decode_sources read

theorem input_member {reg arc os : List Object} {o : Object}
    {mode} (trace : Trace mode reg arc os) (m : o ∈ os) : o ∈ reg ++ arc := by
  induction trace with
  | stop => exact List.mem_append_left _ m
  | @step live pool x result pull _ ih =>
    rcases List.mem_append.mp (ih m) with added | rem
    · rcases List.mem_append.mp added with prior | last
      · exact List.mem_append_left _ prior
      · have eq : o = x := by simpa using last
        exact List.mem_append_right _ (eq.symm ▸ pull.member)
    · exact List.mem_append_right _ (List.mem_of_mem_erase ((LinkResolve.remainder_perm ..).mem_iff.mp rem))

theorem Sources.member {reg arc opt i os o} (h : Sources reg arc opt i)
    (trace : i.extraction os) (selected : o ∈ os) :
    o ∈ opt.extra .reference ∨
      ∃ (idx : Nat) (b : ByteArray) (f : FileInfo), (reg ++ arc)[idx]? = some b ∧ readInfoAs 8 1 b = .ok f ∧
        Tables b f ∧ Declarations idx b f o := by
  obtain ⟨objs,left,right,len,rows⟩ := h
  have m := input_member trace selected
  rw [left,right,List.append_assoc,List.take_append_drop] at m
  rcases List.mem_append.mp m with assigned | present
  · exact .inl assigned
  obtain ⟨idx,atRow⟩ := List.mem_iff_getElem?.mp present
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp atRow
  rw [len] at bound
  have file := List.getElem?_eq_getElem bound
  obtain ⟨u,f,yes,read,raw,_,decl⟩ := rows idx _ file
  rw [atRow] at yes
  cases yes
  exact .inr ⟨idx,_,f,file,read,raw,decl (by rw [(select_exact _ _).mpr trace]; exact selected)⟩

def OriginDef (inputs : List ByteArray) (d : Defn) : Prop :=
  ∃ (idx : Nat) (b : ByteArray) (f : FileInfo) (i : Nat) (sym : Symbol),
    inputs[idx]? = some b ∧ readInfoAs 8 1 b = .ok f ∧ Tables b f ∧
    f.symbols[i]? = some sym ∧ i < 2^32 ∧
    defines f sym ∧ Bounds f sym ∧
    (sym.sect = inputAbs ∨ ∃ sec, f.sections[sym.sect]? = some sec ∧
      SectionRow b sym.sect sec ∧ sym.value + sym.size ≤ sec.size) ∧
    d = fromSymbol idx i sym

def CommonRow (inputs : List ByteArray) (d : Defn) (name : List Nat) : Prop :=
  ∃ (idx : Nat) (b : ByteArray) (f : FileInfo) (i : Nat) (sym : Symbol),
    inputs[idx]? = some b ∧ readInfoAs 8 1 b = .ok f ∧ Tables b f ∧
    f.symbols[i]? = some sym ∧ isCommon sym.sect ∧ sym.binding = 1 ∧ (sym.kind = 1 ∨ sym.kind = 5) ∧
    sym.value > 0 ∧ maxAlignment % sym.value = 0 ∧
    d = fromSymbol idx i sym ∧ sym.name = name

theorem Sources.raw {reg arc opt i d} (h : Sources reg arc opt i)
    (m : d ∈ unmasked i) :
    (∃ a ∈ opt.definitions, d = a.defn) ∨ OriginDef (reg ++ arc) d ∨
      ∃ name, d.common = some name ∧ CommonRow (reg ++ arc) d name := by
  obtain ⟨⟨o,selected,decl⟩,_⟩ := (unmasked_exact ..).mp m
  rcases h.member ((select_exact i _).mp rfl) selected with assigned | ⟨idx,b,f,slot,read,raw,table⟩
  · simp only [LinkOptions.extra,List.mem_singleton] at assigned
    subst o
    obtain ⟨a,mem,eq⟩ := List.mem_map.mp decl
    exact .inl ⟨a,mem,eq.symm⟩
  obtain ⟨index,sym,pos,yes,eq⟩ := (table.definition d).mp decl
  have limit := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp pos).choose table.count
  have bounds := table.bounds index sym pos
  right
  rcases (bounds.2 yes).2.2 with absolute | ⟨sec,atRow,fits⟩ | ⟨tag,common⟩
  · exact .inl ⟨idx,b,f,index,sym,slot,read,raw,pos,limit,yes,bounds,.inl absolute,eq.symm⟩
  · exact .inl ⟨idx,b,f,index,sym,slot,read,raw,pos,limit,yes,bounds,
      .inr ⟨sec,atRow,raw.2.2.1 _ _ atRow,fits⟩,eq.symm⟩
  obtain ⟨global,kind,align,page⟩ := common
  exact .inr ⟨sym.name,by rw [← eq];simp [fromSymbol,tag],
    idx,b,f,index,sym,slot,read,raw,pos,tag,global,kind,align,page,eq.symm,rfl⟩

theorem regular_section {b f} {sym : Symbol} (raw : Tables b f)
    (span : sym.sect = inputAbs ∨ ∃ sec, f.sections[sym.sect]? = some sec ∧
       SectionRow b sym.sect sec ∧ sym.value + sym.size ≤ sec.size) :
    ¬isCommon sym.sect := by
  rcases span with abs | ⟨sec,pos,_⟩
  · rw [abs]; decide
  have limit := Nat.lt_trans (Array.getElem?_eq_some_iff.mp pos).choose raw.2.1
  exact LinkIndex.physical limit

theorem OriginDef.regular {inputs d} (h : OriginDef inputs d) : d.common = none := by
  obtain ⟨_,_,_,_,sym,_,_,raw,_,_,_,_,span,rfl⟩ := h
  simp [fromSymbol,regular_section raw (sym := sym) span]

theorem Sources.request {reg arc opt i d name} (h : Sources reg arc opt i)
    (m : d ∈ unmasked i) (tentative : d.common = some name) :
    CommonRow (reg ++ arc) d name := by
  rcases h.raw m with ⟨a,_,rfl⟩ | regular | ⟨n,yes,row⟩
  · contradiction
  · rw [regular.regular] at tentative
    contradiction
  rw [yes] at tentative
  cases tentative
  exact row

theorem Sources.candidate {reg arc opt i os k d} (h : Sources reg arc opt i)
    (trace : i.extraction os) (m : d ∈ ordered os k) :
    d.key = k ∧ ((∃ a ∈ opt.definitions, d = a.defn) ∨
      OriginDef (reg ++ arc) d ∨ ∃ c ∈ allocations (unmasked i), d = c.defn) := by
  rw [← ordered_eq trace] at m
  obtain ⟨src,key⟩ := (candidates_exact ..).mp m
  refine ⟨key,?_⟩
  rcases src with ⟨ordinary,old⟩ | ⟨c,row,rfl⟩
  · rcases h.raw ((unmasked_exact ..).mpr old) with cmd | physical | ⟨_,eq,_⟩
    · exact .inl cmd
    · exact .inr (.inl physical)
    rw [ordinary] at eq
    contradiction
  exact .inr (.inr ⟨c,row,rfl⟩)

theorem Sources.demand {reg arc opt i os r} (h : Sources reg arc opt i)
    (trace : i.extraction os) (m : r ∈ os.flatMap Object.refs) :
    (∃ n ∈ opt.start :: opt.forced, r = ⟨key n.bytes,false⟩) ∨
    ∃ (idx : Nat) (b : ByteArray) (f : FileInfo) (n : Nat) (sym : Symbol),
      (reg ++ arc)[idx]? = some b ∧ readInfoAs 8 1 b = .ok f ∧ Tables b f ∧
      f.symbols[n]? = some sym ∧ demands sym ∧ Bounds f sym ∧
      r = ⟨key sym.name,sym.binding == 2⟩ := by
  obtain ⟨o,selected,decl⟩ := List.mem_flatMap.mp m
  rcases h.member trace selected with assigned | ⟨idx,b,f,slot,read,raw,table⟩
  · simp only [LinkOptions.extra,List.mem_singleton] at assigned
    subst o
    simp only [Object.refs,LinkOptions.command,List.append_nil] at decl
    obtain ⟨name,mem,eq⟩ := List.mem_map.mp decl
    exact .inl ⟨name,mem,eq.symm⟩
  right
  obtain ⟨n,sym,pos,yes,eq⟩ := (table.reference r).mp decl
  exact ⟨idx,b,f,n,sym,slot,read,raw,pos,yes,table.bounds n sym pos,eq.symm⟩

end LinkObjects

namespace LinkReference
open LinkResolve LinkObjects

theorem input_declarations {r : Request} {j : Job} (ok : prepare r = .ok j) :
    ∃ ms, r.members = .ok ms ∧ Sources r.regular ms r.options j.source.input := by
  obtain ⟨ms,read,input⟩ := prepared_inputs ok
  exact ⟨ms,read,sources input⟩

/-- Ordinary definitions come from one row. Allocated COMMON objects
can have a different row for their alignment and for their size. -/
theorem winner_origin {r : Request} {j : Job} (ok : prepare r = .ok j)
    {k : Nat} {d : Defn} (win : lookup j.source.input k = some d) :
    d.key = k ∧ ((∃ a ∈ r.options.definitions, d = a.defn) ∨
      (∃ ms, r.members = .ok ms ∧ OriginDef (r.regular ++ ms) d) ∨
      ∃ c ∈ allocations (unmasked j.source.input), d = c.defn) := by
  obtain ⟨ms,read,inputs⟩ := input_declarations ok
  have trace := (select_exact j.source.input _).mp rfl
  have chosen := (lookup_ordered trace k d).mp win
  have member := selected_member ((winner_exact _ _).mpr chosen)
  obtain ⟨name,src⟩ := inputs.candidate trace member
  exact ⟨name,src.imp_right fun result => result.imp_left fun raw => ⟨ms,read,raw⟩⟩

open LinkLayout LinkPlan Relr.Elf Relr.Elf.Objects

theorem common_origin {r : Request} {j : Job} (ok : prepare r = .ok j)
    {c : Common} (live : c ∈ allocations (unmasked j.source.input)) :
    ∃ ms d, r.members = .ok ms ∧ d ∈ unmasked j.source.input ∧
      d.key = c.key ∧ d.common = some c.name ∧ CommonRow (r.regular ++ ms) d c.name := by
  obtain ⟨ms,read,inputs⟩ := input_declarations ok
  obtain ⟨⟨d,m,k,name⟩,_⟩ := allocation_iff.mp live
  exact ⟨ms,d,read,m,k,name,inputs.request m name⟩

theorem common_name {r : Request} {j : Job} (ok : prepare r = .ok j)
    {c : Common} (live : c ∈ allocations (unmasked j.source.input)) :
    key c.name = c.key ∧ (∀ b ∈ c.name, b < 256) := by
  obtain ⟨_,_,_,_,k,_,_,_,_,_,sym,_,_,raw,slot,_,global,_,_,_,rfl,eq⟩ := common_origin ok live
  obtain ⟨_,_,_,_,_,_,_,_,small⟩ := raw.symbol slot
  rw [← eq]
  exact ⟨by simpa [fromSymbol,global] using k,small⟩

/-- A size relocation with a physical winner reads the eight-byte st_size
of that row. A command-line assignment has no such row and contributes zero. -/
theorem size_origin {r : Request} {j : Job} {b : ByteArray} {l : Layout}
    (ok : prepare r = .ok j) (file : Implements j l b)
    {a : Site} {k : Nat} {d : Defn} (live : a ∈ sites j.source (oracle j.source.input))
    (named : a.key = some k) (kind : a.kind.isSize) (win : lookup j.source.input k = some d) :
    let reads := fun n : Nat =>
      memory b ((atId l a.owner).address + a.offset) a.kind.form.width =
        (Relr.octets a.kind.form.width (a.kind.form.bits ((n : Int) + a.addend))).map some
    d.key = k ∧ ((∃ a ∈ r.options.definitions, d = a.defn ∧ reads 0) ∨
      ∃ ms idx src f st strings i sym,
        r.members = .ok ms ∧ (r.regular ++ ms)[idx]? = some src ∧ readInfoAs 8 1 src = .ok f ∧
        f.sections[f.table]? = some st ∧ st.kind = 2 ∧ st.start+st.size ≤ src.size ∧
        f.sections[st.link]? = some strings ∧ strings.kind = 3 ∧ f.symbols[i]? = some sym ∧
        SymbolRow src st strings i sym ∧ d.size = sym.size ∧
        (d = fromSymbol idx i sym ∨ (isCommon sym.sect ∧ d.key = key sym.name)) ∧
        reads (number src (st.start + i*24 + 16) 8)) := by
  intro reads
  have content := size_bytes file (supported ok) live named kind
  rw [win] at content
  change reads d.size at content
  obtain ⟨name,src⟩ := winner_origin ok win
  refine ⟨name,?_⟩
  rcases src with ⟨v,assign,rfl⟩ | ⟨ms,archive,idx,src,f,i,sym,pos,read,raw,row,_,_,_,_,eq⟩ |
      ⟨c,allocated,rfl⟩
  · exact .inl ⟨v,assign,rfl,content⟩
  · obtain ⟨st,strings,s,ty,span,ss,str,symbol,_⟩ := raw.symbol row
    refine .inr ⟨ms,idx,src,f,st,strings,i,sym,archive,pos,read,s,ty,span,ss,str,row,symbol,
      by rw [eq];rfl,.inl eq,?_⟩
    rw [eq] at content
    change reads sym.size at content
    rwa [symbol.2.2.2.2.2.2] at content
  obtain ⟨d,mem,size⟩ := (maxima allocated).1.1
  obtain ⟨inPlan,tentative,same⟩ := requests_iff.mp mem
  obtain ⟨label,yes⟩ := Option.ne_none_iff_exists'.mp tentative
  obtain ⟨ms,archive,inputs⟩ := input_declarations ok
  obtain ⟨idx,src,f,i,sym,pos,read,raw,row,tag,global,_,_,_,rfl,_⟩ := inputs.request inPlan yes
  obtain ⟨st,strings,s,ty,span,ss,str,symbol,_⟩ := raw.symbol row
  change sym.size = c.size at size
  refine .inr ⟨ms,idx,src,f,st,strings,i,sym,archive,pos,read,s,ty,span,ss,str,row,symbol,
    size.symm,.inr ⟨tag,by simpa [Common.defn,fromSymbol,global] using same.symm⟩,?_⟩
  change reads c.size at content
  rwa [← size,symbol.2.2.2.2.2.2] at content

end LinkReference
