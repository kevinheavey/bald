import LinkReferenceWinners
import LinkOnceFacts

/-! Each COMDAT signature uses symbol or section name bytes. A discarded id names
a section of the contributing file. It can never mask an absolute definition. -/
namespace LinkObjects
open LinkResolve Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def GroupRow (flags file : Nat) (b : ByteArray) (f : FileInfo) (s : Section) (g : Group) : Prop :=
  s.kind = 17 ∧ s.link = f.table ∧ s.size ≥ 8 ∧ s.size % 4 = 0 ∧
  s.start+s.size ≤ b.size ∧ number b s.start 4 = flags ∧
  (∃ sym name, f.symbols[s.info]? = some sym ∧ groupName b f sym = .ok name ∧
    name ≠ [] ∧ g.signature = key name) ∧
  g.sections.length = s.size/4 - 1 ∧
  ∀ n id, g.sections[n]? = some id →
    let p := s.start+4+n*4
    p+4 ≤ s.start+s.size ∧
    id = number b p 4 + LinkIndex.stride * file ∧ 0 < number b p 4 ∧ number b p 4 < f.sections.size

variable {file : Nat} {b : ByteArray} {f : FileInfo} {o : Object}

theorem groupName_source {sym : Symbol} {name} (ok : groupName b f sym = .ok name) :
    (sym.name ≠ [] ∧ sym.name = name) ∨
    (sym.name = [] ∧ sym.info = 3 ∧ ∃ sec strings,
      f.sections[sym.sect]? = some sec ∧ f.sections[sectionNames b]? = some strings ∧
      StringBytes b (strings.start + number b (number b 40 8 + 64*sec.index) 4)
        (strings.start+strings.size) name) := by
  unfold groupName at ok
  split at ok
  · rename_i nonempty
    exact .inl ⟨by simpa using nonempty,Except.ok.inj ok⟩
  rename_i empty
  obtain ⟨_,flag,more⟩ := bind_read ok
  split at more <;> try contradiction
  rename_i sec index
  split at more <;> try contradiction
  rename_i strings table
  obtain ⟨_,_,read⟩ := bind_read more
  have fields := checked flag
  simp at fields
  exact .inr ⟨by simpa using empty,fields.1.1.1.1,sec,strings,index,table,string_iff.mp read⟩

/-- This name signs a group: that of its symbol or, if an unnamed symbol of a section signs it, that of the section. The value and
size of such a symbol do not matter, though assemblers leave them zero and `groupName` asks for that. -/
inductive Signs (b : ByteArray) (f : FileInfo) (sym : Symbol) (n : List Nat) : Prop
  | own : sym.name ≠ [] → n = sym.name → Signs b f sym n
  | place {s names : Section} : sym.name = [] → sym.info = 3 → f.sections[sym.sect]? = some s → f.sections[sectionNames b]? = some names →
      names.kind = 3 → nameAt b names (number b (number b 40 8 + 64*s.index) 4) = .ok n → Signs b f sym n

theorem groupName_signs {sym : Symbol} {n} (ok : groupName b f sym = .ok n) : Signs b f sym n := by
  unfold groupName at ok
  split at ok
  · rename_i some_
    exact .own (by simpa using some_) (Except.ok.inj ok).symm
  · rename_i none_
    obtain ⟨_,shape,ok⟩ := bind_read ok
    have shape := checked shape
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at shape
    split at ok <;> try contradiction
    rename_i s sect
    split at ok <;> try contradiction
    rename_i names table
    obtain ⟨_,good,ok⟩ := bind_read ok
    have good := checked good
    simp only [Bool.and_eq_true,beq_iff_eq] at good
    exact .place (by simpa using none_) shape.1.1.1.1 sect table good.1 ok

theorem groupName_small {sym : Symbol} {i : Nat} {name : List Nat} (table : Tables b f)
    (row : f.symbols[i]? = some sym) (ok : groupName b f sym = .ok name) :
    ∀ c ∈ name, c < 256 := by
  rcases groupName_source ok with ⟨_,rfl⟩ | ⟨_,_,_,_,_,_,bytes⟩
  · obtain ⟨_,_,_,_,_,_,_,_,small⟩ := table.symbol row
    exact small
  exact bytes.small

private theorem group_row {flags : Nat} (ok : readInfoAs 8 1 b = .ok f) {s : Section} {g : Group}
    (m : s ∈ f.sections.toList) (kind : s.kind = 17) (read : readGroupAs flags file b f s = .ok g) :
    GroupRow flags file b f s g := by
  obtain ⟨_,valid,more⟩ := bind_read read
  split at more <;> try contradiction
  rename_i sym found
  obtain ⟨name,signature,more⟩ := bind_read more
  obtain ⟨_,checkedMembers,h⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq] at h
  subst g
  have head := checked valid
  simp at head
  have test := checked checkedMembers
  simp only [Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq] at test
  refine ⟨kind,head.1.1.1,head.1.1.2,head.1.2,extent ok m (.inr (.inr kind)),head.2,
    ⟨sym,name,found,signature,by simpa using test.1,rfl⟩,by simp,?_⟩
  intro n id atRow
  have limit := (List.getElem?_eq_some_iff.mp atRow).choose
  simp at limit
  simp only [List.getElem?_map,List.getElem?_range limit,Option.map_some,Option.some.injEq] at atRow
  refine ⟨by omega,atRow.symm,test.2 _ ?_⟩
  exact List.mem_map.mpr ⟨n,List.mem_range.mpr limit,rfl⟩

theorem Declarations.group_rows (h : Declarations file b f o) (ok : readInfoAs 8 1 b = .ok f) :
    o.groups.length = (groupHeaders b f true).length ∧
    ∀ (i : Nat) s, (groupHeaders b f true)[i]? = some s →
      ∃ g, o.groups[i]? = some g ∧ GroupRow 1 file b f s g := by
  obtain ⟨len,rows⟩ := read_slots h.groups
  refine ⟨len,?_⟩
  intro i s row
  obtain ⟨m,flag⟩ := List.mem_filter.mp (List.mem_of_getElem? row)
  obtain ⟨g,atRow,read⟩ := rows i s row
  exact ⟨g,atRow,group_row ok m (beq_iff_eq.mp ((Bool.and_eq_true ..).mp flag).1) read⟩

theorem Declarations.ordinary_rows (h : Declarations file b f o) (ok : readInfoAs 8 1 b = .ok f) :
    o.ordinaryGroups.length = (groupHeaders b f false).length ∧
    ∀ (i : Nat) s, (groupHeaders b f false)[i]? = some s →
      ∃ g, o.ordinaryGroups[i]? = some g ∧ g ∈ o.sectionGroups ∧ GroupRow 0 file b f s g := by
  obtain ⟨len,rows⟩ := read_slots h.ordinary
  refine ⟨len,?_⟩
  intro i s row
  obtain ⟨m,flag⟩ := List.mem_filter.mp (List.mem_of_getElem? row)
  obtain ⟨g,atRow,read⟩ := rows i s row
  exact ⟨g,atRow,List.mem_append_right _ (List.mem_of_getElem? atRow),
    group_row ok m (beq_iff_eq.mp ((Bool.and_eq_true ..).mp flag).1) read⟩

/-- A deduplication key is either a physical group signature or a
legacy section name. In the legacy/COMDAT comparison, the suffix is
also a key if the selected files contain a matching single member. -/
def GroupSource (os : List Object) (idx : Nat) (b : ByteArray) (f : FileInfo)
    (g : Group) (name : List Nat) :=
  (∃ (sec : Section) (sym : Symbol), f.sections[sec.index]? = some sec ∧ GroupRow 1 idx b f sec g ∧
     f.symbols[sec.info]? = some sym ∧ groupName b f sym = .ok name) ∨
  (∃ strings r, f.sections[sectionNames b]? = some strings ∧ r ∈ LinkOnce.rows b f strings ∧
    g ∈ (LinkOnce.fromRow key idx b f strings r).claims os ∧
    (name = 0 :: r.1 ∨ name = LinkOnce.suffix r.1))

structure GroupFact (os : List Object) (idx : Nat) (b : ByteArray) (f : FileInfo)
    (g : Group) (name : List Nat) : Prop where
  source : GroupSource os idx b f g name
  nonempty : name ≠ []
  small : ∀ c ∈ name, c < 256
  spelling : g.signature = key name
  length : g.sections.length ≤ b.size ∨ g.sections.length ≤ 2
  members : ∀ id ∈ g.sections, ∃ n, id = n + LinkIndex.stride * idx ∧ 0 < n ∧ n < f.sections.size

private theorem legacy_group {os : List Object} {g : Group} {strings : Section} {r : LinkOnce.Row}
    (table : Tables b f) (names : f.sections[sectionNames b]? = some strings)
    (record : r ∈ LinkOnce.rows b f strings)
    (claim : g ∈ (LinkOnce.fromRow key file b f strings r).claims os) :
    ∃ name, GroupFact os file b f g name := by
  obtain ⟨_,_,spelled,nonempty,_⟩ := LinkOnce.physical record
  have small : ∀ c ∈ r.1, c < 256 := (string_iff.mp spelled).small
  obtain ⟨len,members⟩ := LinkOnce.members record claim
  have bounds : ∀ id ∈ g.sections, ∃ n, id = n + LinkIndex.stride * file ∧ 0 < n ∧
      n < f.sections.size := by
    intro id m
    obtain ⟨sec,whereAt,pos,eq⟩ := members id m
    obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp whereAt
    rw [Array.getElem?_toList] at atRow
    refine ⟨sec.index,eq,pos,?_⟩
    rw [(table.2.2.1 i sec atRow).2.1]
    exact (Array.getElem?_eq_some_iff.mp atRow).choose
  rcases (LinkOnce.claims claim).2 with full | ⟨mixed,_⟩
  · refine ⟨0 :: r.1,Or.inr ⟨strings,r,names,record,claim,.inl rfl⟩,by simp,?_,full,.inr len,bounds⟩
    simpa using small
  · exact ⟨LinkOnce.suffix r.1,Or.inr ⟨strings,r,names,record,claim,.inr rfl⟩,nonempty,
      fun c m => small c (LinkOnce.suffix_subset _ m),mixed,.inr len,bounds⟩

theorem Sources.group {reg arc opt i os g} (h : Sources reg arc opt i)
    (trace : i.extraction os) (member : g ∈ competing os) :
    ∃ (idx : Nat) (src : ByteArray) (info : FileInfo) (name : List Nat),
      (reg ++ arc)[idx]? = some src ∧ readInfoAs 8 1 src = .ok info ∧ Tables src info ∧
      GroupFact os idx src info g name := by
  obtain ⟨obj,selected,mem⟩ := List.mem_flatMap.mp member
  rcases h.member trace selected with assigned | ⟨idx,src,info,slot,read,raw,table⟩
  · simp [LinkOptions.extra] at assigned
    subst obj
    simp [LinkOptions.command] at mem
  rcases List.mem_append.mp mem with physical | legacy
  · obtain ⟨sec,active,parsed⟩ := (read_map table.groups g).mp physical
    obtain ⟨m,flag⟩ := List.mem_filter.mp active
    obtain ⟨n,row⟩ := List.mem_iff_getElem?.mp m
    rw [Array.getElem?_toList] at row
    have atSec := row
    rw [← (raw.2.2.1 n sec row).2.1] at atSec
    have proof := group_row read m (beq_iff_eq.mp ((Bool.and_eq_true ..).mp flag).1) parsed
    obtain ⟨_,_,_,_,endAt,_,⟨sym,name,hit,spell,nm,eq⟩,len,rows⟩ := id proof
    refine ⟨idx,src,info,name,slot,read,raw,Or.inl ⟨sec,sym,atSec,proof,hit,spell⟩,nm,
      groupName_small raw hit spell,eq,by omega,?_⟩
    intro sid sidMem
    obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp sidMem
    obtain ⟨_,value,positive,limit⟩ := rows i sid atRow
    exact ⟨_,value,positive,limit⟩
  · obtain ⟨x,prior,claim⟩ := List.mem_flatMap.mp legacy
    obtain ⟨strings,names,eq⟩ := table.linkonce
    rw [eq] at prior
    obtain ⟨r,record,rfl⟩ := LinkOnce.source prior
    obtain ⟨name,facts⟩ := legacy_group raw names record (file := idx) (os := os) (g := g) claim
    exact ⟨idx,src,info,name,slot,read,raw,facts⟩

end LinkObjects

namespace LinkReference
open LinkObjects LinkResolve Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096

variable {r : Request} {j : Job}

def Signature (files : List ByteArray) (os : List Object) (g : Group) (name : List Nat) : Prop :=
  ∃ (idx : Nat) (b : ByteArray) (f : FileInfo),
    files[idx]? = some b ∧ readInfoAs 8 1 b = .ok f ∧ Tables b f ∧
    GroupFact os idx b f g name

/-- Every mask entry has an earlier claim on the same nonempty key,
in extraction order. The masked section has a positive physical index
in the losing file, including when the section uses extended numbering. -/
theorem discarded_group (ok : prepare r = .ok j) {sid : Nat} (discard : sid ∈ discarded j.source.input) :
    0 < sid % LinkIndex.stride ∧ sid % LinkIndex.stride < 0x100000000 ∧
    ∃ ms before g after earlier name, r.members = .ok ms ∧
      competing (select j.source.input) = before ++ g :: after ∧
      earlier ∈ before ∧ sid ∈ g.sections ∧ name ≠ [] ∧
      Signature (r.regular ++ ms) (select j.source.input) g name ∧ Signature (r.regular ++ ms) (select j.source.input) earlier name := by
  obtain ⟨ms,archive,inputs⟩ := input_declarations ok
  have trace := (select_exact j.source.input _).mp rfl
  obtain ⟨before,g,after,seq,m,prior⟩ := (losers_exact ..).mp discard
  obtain ⟨earlier,member,same⟩ := prior.resolve_left (by simp)
  have first : earlier ∈ competing (select j.source.input) :=
    seq.symm ▸ List.mem_append_left _ member
  have second : g ∈ competing (select j.source.input) := by simp [seq]
  obtain ⟨idx,b,f,name,pos,read,table,row⟩ := inputs.group trace second
  obtain ⟨n,src,d,s,prev,raw,t,other⟩ := inputs.group trace first
  obtain ⟨i,value,positive,limit⟩ := row.members sid m
  have bound := Nat.lt_trans limit table.2.1
  have eq := key_unique other.small row.small (other.spelling.symm.trans (same.trans row.spelling))
  subst s
  have rem := (LinkIndex.split (i := idx) (by exact Nat.lt_trans bound (by decide))).2
  exact ⟨by rwa [value,rem],by rwa [value,rem],ms,before,g,after,earlier,name,archive,
    seq,member,m,row.nonempty,⟨idx,b,f,pos,read,table,row⟩,⟨n,src,d,prev,raw,t,other⟩⟩

theorem constant_live (ok : prepare r = .ok j) (idx : Nat) :
    0 ∉ discarded j.source.input ∧ inputAbs + LinkIndex.stride * idx ∉ discarded j.source.input := by
  constructor
  · intro h
    have bad := (discarded_group ok h).1
    unfold LinkIndex.stride at bad
    omega
  · intro h
    have bad := (discarded_group ok h).2.1
    unfold inputAbs LinkIndex.stride at bad
    omega

theorem regular_prefix {live arc os} {mode} (trace : Trace mode live arc os) :
    ∃ rest, os = live ++ rest := by
  induction trace with
  | stop => exact ⟨[],by simp⟩
  | @step live pool o result _ _ ih =>
    obtain ⟨rest,eq⟩ := ih
    exact ⟨o :: rest,by simp [eq]⟩

theorem strong_wins (ok : prepare r = .ok j) {k d}
    (hit : d ∈ strong (candidates j.source.input k)) : lookup j.source.input k = some d := by
  obtain ⟨_,_,parse⟩ := prepared_inputs ok
  have unique := (parsed_plan parse).sound.1 k
  rw [lookup_exact]
  cases eq : strong (candidates j.source.input k) with
  | nil => rw [eq] at hit; contradiction
  | cons x xs =>
    rw [eq] at unique hit
    cases xs with
    | cons => simp at unique
    | nil => simp only [List.mem_singleton] at hit; rw [hit]; rfl

theorem assignment_wins (ok : prepare r = .ok j) {a : Assignment} (h : a ∈ r.options.definitions) :
    lookup j.source.input (key a.name.bytes) = some a.defn := by
  obtain ⟨_,_,_,left,_⟩ := input_declarations ok
  obtain ⟨rest,prefix'⟩ := regular_prefix ((select_exact j.source.input _).mp rfl)
  have keep := (constant_live ok 0).1
  have mem : a.defn ∈ (select j.source.input).flatMap Object.defs := by
    rw [prefix',left]
    exact List.mem_flatMap.mpr ⟨_,List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)),
      List.mem_map_of_mem h⟩
  apply strong_wins ok
  refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_,by simp [Assignment.defn]⟩,rfl⟩
  exact List.mem_append_left _ (List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨mem,by simp [Assignment.defn,keep]⟩,rfl⟩)

theorem common_wins (ok : prepare r = .ok j) {c : Common}
    (allocated : c ∈ allocations (unmasked j.source.input)) :
    lookup j.source.input c.key = some c.defn := by
  apply strong_wins ok
  exact List.mem_filter.mpr ⟨(candidates_exact ..).mpr ⟨.inr ⟨c,allocated,rfl⟩,rfl⟩,rfl⟩

end LinkReference
