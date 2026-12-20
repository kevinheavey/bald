import LinkReferenceDefinitions
import LinkReferenceKernel
import LinkReferenceRuntime

/-! Account for every candidate of a live reference using the physical
input stream, including archive members. Bindings are in extraction
order even if it differs from physical archive order. -/
namespace LinkObjects
open LinkResolve Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096

def assignments : Option Nat → List Object
  | none => []
  | some n => [⟨[],[⟨key settingName,0,n,false,0⟩],[],none⟩]

def Sources (reg arc : List ByteArray) (setting : Option Nat) (i : Input) : Prop :=
  ∃ os : List Object, i.regular = assignments setting ++ os.take reg.length ∧
    i.archive = os.drop reg.length ∧ os.length = (reg ++ arc).length ∧
    ∀ (n : Nat) (b : ByteArray), (reg ++ arc)[n]? = some b →
      ∃ o f, os[n]? = some o ∧ readInfoAs 8 1 b = .ok f ∧ Tables b f ∧ Declarations n b f o

theorem sources {reg arc gc setting j}
    (ok : parseInputs reg arc gc setting .reference = .ok j) :
    Sources reg arc setting j.source.input := by
  obtain ⟨⟨i,parts,absolute⟩,read,rest⟩ := bind_read ok
  obtain ⟨units,mapped,more⟩ := bind_read read
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨_,_,next⟩ := bind_read rest
  split at next <;> try contradiction
  obtain ⟨_,_,h⟩ := bind_read next
  simp only [pure,Except.pure,Except.ok.injEq] at h
  subst j
  obtain ⟨len,items⟩ := read_slots mapped
  rw [List.indexed_length] at len
  refine ⟨units.map UnitFile.object,?_,?_,by simp [len],?_⟩
  · change i.regular = _
    rw [← assembled.1]
    cases setting <;> rfl
  · change i.archive = _
    rw [← assembled.1]
  · intro n b member
    have pos : (reg ++ arc).indexed[n]? = some (n,b) := by
      obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp member
      rw [List.getElem?_eq_getElem (by simpa using lt),List.getElem_indexed,eq]
    obtain ⟨u,idx,parsed⟩ := items n _ pos
    obtain ⟨f,md,file,metadataOk,obj,_⟩ := unit_parts parsed
    exact ⟨u.object,f,by simp [idx],file,tables file,by rw [obj]; exact declarations metadataOk⟩

theorem input_member {reg arc os : List Object} {o : Object}
    (trace : Trace reg arc os) (m : o ∈ os) : o ∈ reg ++ arc := by
  induction trace with
  | stop => exact List.mem_append_left _ m
  | @step live pool x result pull _ ih =>
    rcases List.mem_append.mp (ih m) with added | rem
    · rcases List.mem_append.mp added with prior | last
      · exact List.mem_append_left _ prior
      · have eq : o = x := by simpa using last
        exact List.mem_append_right _ (eq.symm ▸ pull.member)
    · exact List.mem_append_right _ (List.mem_of_mem_erase rem)

theorem Sources.member {reg arc setting i os o} (h : Sources reg arc setting i)
    (trace : Trace i.regular i.archive os) (selected : o ∈ os) :
    o ∈ assignments setting ∨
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
  obtain ⟨u,f,yes,read,raw,decl⟩ := rows idx _ file
  rw [atRow] at yes
  cases yes
  exact .inr ⟨idx,_,f,file,read,raw,decl⟩

def OriginDef (inputs : List ByteArray) (d : Defn) : Prop :=
  ∃ (idx : Nat) (b : ByteArray) (f : FileInfo) (i : Nat) (sym : Symbol),
    inputs[idx]? = some b ∧ readInfoAs 8 1 b = .ok f ∧ Tables b f ∧
    f.symbols[i]? = some sym ∧ i < 2^32 ∧
    defines f sym ∧ Bounds f sym ∧
    (sym.sect = shnAbs ∨ ∃ sec, f.sections[sym.sect]? = some sec ∧
      SectionRow b sym.sect sec ∧ sym.value + sym.size ≤ sec.size) ∧
    d = fromSymbol idx i sym

theorem Sources.candidate {reg arc setting i os k d} (h : Sources reg arc setting i)
    (trace : Trace i.regular i.archive os) (m : d ∈ ordered os k) :
    d.key = k ∧ ((∃ v, setting = some v ∧ d = ⟨key settingName,0,v,false,0⟩) ∨
      OriginDef (reg ++ arc) d) := by
  classical
  obtain ⟨member,test⟩ := List.mem_filter.mp m
  refine ⟨(of_decide_eq_true test).2,?_⟩
  obtain ⟨o,selected,decl⟩ := List.mem_flatMap.mp member
  rcases h.member trace selected with assigned | ⟨idx,b,f,slot,read,raw,table⟩
  · cases setting with
    | none => contradiction
    | some v =>
      simp [assignments] at assigned
      subst o
      exact .inl ⟨v,rfl,by simpa using decl⟩
  obtain ⟨index,sym,pos,yes,eq⟩ := (table.definition d).mp decl
  have limit := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp pos).choose table.count
  have bounds := table.bounds index sym pos
  refine .inr ⟨idx,b,f,index,sym,slot,read,raw,pos,limit,yes,bounds,?_,eq.symm⟩
  rcases (bounds.2 yes).2.2 with absolute | ⟨sec,atRow,fits⟩
  · exact .inl absolute
  exact .inr ⟨sec,atRow,raw.2.2.1 _ _ atRow,fits⟩

theorem Sources.demand {reg arc setting i os r} (h : Sources reg arc setting i)
    (trace : Trace i.regular i.archive os) (m : r ∈ os.flatMap Object.refs) :
    ∃ (idx : Nat) (b : ByteArray) (f : FileInfo) (n : Nat) (sym : Symbol),
      (reg ++ arc)[idx]? = some b ∧ readInfoAs 8 1 b = .ok f ∧ Tables b f ∧
      f.symbols[n]? = some sym ∧ demands sym ∧ Bounds f sym ∧
      r = ⟨key sym.name,sym.binding == 2⟩ := by
  obtain ⟨o,selected,decl⟩ := List.mem_flatMap.mp m
  rcases h.member trace selected with assigned | ⟨idx,b,f,slot,read,raw,table⟩
  · cases setting <;> simp [assignments] at assigned
    subst o
    contradiction
  obtain ⟨n,sym,pos,yes,eq⟩ := (table.reference r).mp decl
  exact ⟨idx,b,f,n,sym,slot,read,raw,pos,yes,table.bounds n sym pos,eq.symm⟩

end LinkObjects

namespace LinkReference
open LinkResolve LinkObjects

theorem input_declarations {r : Request} {j : Job} (ok : prepare r = .ok j) :
    ∃ ms, r.members = .ok ms ∧ Sources r.regular ms r.setting j.source.input := by
  obtain ⟨ms,read,input⟩ := prepared_inputs ok
  exact ⟨ms,read,sources input⟩

/-- In particular the selected size and offset are the fields of one
specific input record, even after archive extraction and COMDAT. -/
theorem winner_origin {r : Request} {j : Job} (ok : prepare r = .ok j)
    {k : Nat} {d : Defn} (win : lookup j.source.input k = some d) :
    d.key = k ∧ ((∃ v, r.setting = some v ∧ d = ⟨key settingName,0,v,false,0⟩) ∨
      ∃ ms, r.members = .ok ms ∧ OriginDef (r.regular ++ ms) d) := by
  obtain ⟨ms,read,inputs⟩ := input_declarations ok
  have trace := (select_exact j.source.input _).mp rfl
  have chosen := (lookup_ordered trace k d).mp win
  have member := selected_member ((winner_exact _ _).mpr chosen)
  obtain ⟨name,src⟩ := inputs.candidate trace member
  exact ⟨name,src.imp_right fun raw => ⟨ms,read,raw⟩⟩

open LinkLayout LinkPlan Relr.Elf Relr.Elf.Objects

/-- A size relocation with a physical winner reads the eight-byte st_size
of that row. A command-line assignment has no such row and contributes zero. -/
theorem size_origin {r : Request} {j : Job} {b : ByteArray} {l : Layout}
    (ok : prepare r = .ok j) (file : Implements j l b)
    {a : Site} {k : Nat} {d : Defn} (live : a ∈ sites j.source (oracle j.source.input))
    (named : a.key = some k) (kind : a.kind.isSize) (win : lookup j.source.input k = some d) :
    let reads := fun n : Nat =>
      memory b ((atId l a.owner).address + a.offset) a.kind.form.width =
        (Relr.octets a.kind.form.width (a.kind.form.bits ((n : Int) + a.addend))).map some
    d.key = k ∧ ((r.setting = some d.value ∧ d.sectionId = 0 ∧ reads 0) ∨
      ∃ ms idx src f st strings i sym,
        r.members = .ok ms ∧ (r.regular ++ ms)[idx]? = some src ∧ readInfoAs 8 1 src = .ok f ∧
        f.sections[f.table]? = some st ∧ st.kind = 2 ∧ st.start+st.size ≤ src.size ∧
        f.sections[st.link]? = some strings ∧ strings.kind = 3 ∧ f.symbols[i]? = some sym ∧
        SymbolRow src st strings i sym ∧ d = fromSymbol idx i sym ∧
        reads (number src (st.start + i*24 + 16) 8)) := by
  intro reads
  have content := size_bytes file (supported ok) live named kind
  rw [win] at content
  change reads d.size at content
  obtain ⟨name,src⟩ := winner_origin ok win
  refine ⟨name,?_⟩
  rcases src with ⟨v,assign,rfl⟩ | ⟨ms,archive,idx,src,f,i,sym,pos,read,raw,row,_,_,_,_,eq⟩
  · exact .inl ⟨assign,rfl,content⟩
  obtain ⟨st,strings,s,ty,span,ss,str,symbol,_⟩ := raw.symbol row
  refine .inr ⟨ms,idx,src,f,st,strings,i,sym,archive,pos,read,s,ty,span,ss,str,row,symbol,eq,?_⟩
  rw [eq] at content
  change reads sym.size at content
  rwa [symbol.2.2.2.2.2.2] at content

end LinkReference
