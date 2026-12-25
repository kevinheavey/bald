import LiveTables
import LiveSources

/-! Stage 82: the edges that Bald's tables have at least lead wherever the reference's edges lead. The reference reads edited copies of
the files, so each of its edges is followed back to the relocation, group or section header of the file that Bald read. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference Relr.Elf Relr.Elf.Objects
open LinkResolve hiding Demand
variable {σ : Type} [Foreign σ]

/-- The section that a symbol of a file leads to in Bald. -/
inductive Leads (us : List (Parsed σ)) (b : Binding σ) (file sym : Nat) : Place → Prop
  | own {u x v k} : us[file]? = some u → sym < u.file.first_global.val → u.file.symbols.val[sym]? = some x → v.val = sym →
      u.file.sym_shndx v = .ok k → Leads us b file sym (file,index x k.val)
  | global {g s u x v k} : b.of us file sym = some g → g.def = .Section s → us[s.file.val]? = some u →
      u.file.symbols.val[s.sym.val]? = some x → v.val = s.sym.val → u.file.sym_shndx v = .ok k → Leads us b file sym (s.file.val,index x k.val)

/-- A file as the reference reads it, before any edit. -/
def Holds (raw : List ByteArray) (file : Nat) (b : ByteArray) (f : FileInfo) : Prop := raw[file]? = some b ∧ readInfoAs 8 1 b = .ok f

/-- What the tables of section GC hold at least. The theorems about the functions that fill them say so. A symbol without a definition leads to
section 0, for which there is no edge. -/
structure Follows (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ) (edges : Place → Place → Prop) : Prop where
  uses : ∀ file old f q s n, Holds raw file old f → q ∈ f.sections.toList → q.relocations = true → s ∈ f.sections.toList → q.info = s.index →
    s.flags &&& 2 ≠ 0 → Edited.unwinds old f s = false → (∀ w, Edited.called old f s = some w → ¬Equivalence.Traced w) →
    ∀ sym ∈ Edited.symbolsOf old q, sym ≠ 0 → Leads us b file sym n → Real us n → n.2 ≠ 0 →
      edges (file,s.index) n
  group : ∀ file old f t, Holds raw file old f → t ∈ f.sections.toList → t.kind = 17 → ∀ sec ∈ groupMembers old t, ∀ sec' ∈ groupMembers old t,
    Relation.ReflTransGen edges (file,sec) (file,sec')
  ordered : ∀ file old f s, Holds raw file old f → s ∈ f.sections.toList → s.flags &&& 0x80 ≠ 0 → s.link ≠ 0 → edges (file,s.link) (file,s.index)

/-- What stages 79 to 81 and 90 say about one link. -/
structure Linking (x : Settings) (d : Demand) (raw : List ByteArray) (us : List (Parsed σ)) (m : Match) (b : Binding σ) (opt : LinkOptions)
    (i : Input) (ps : List Part) : Prop where
  same : SameFiles x d raw m i
  reads : SameReading us raw
  unwrapped : x.finish.wrap.isEmpty = true
  decoded : Decoded d opt i ps
  bound : Bound d raw us m b opt i ps

variable {x : Settings} {d : Demand} {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ} {opt : LinkOptions}
  {i : Input} {ps : List Part}

/-- File `file` of Bald is number `idx` of the reference, which reads the edited copy `new`. -/
structure Copy (x : Settings) (d : Demand) (raw : List ByteArray) (us : List (Parsed σ)) (m : Match) (file idx : Nat) (old new : ByteArray)
    (f g : FileInfo) (u : Parsed σ) : Prop where
  holds : Holds raw file old f
  parsed : us[file]? = some u
  reads : Reads u old f
  slot : m.slots[file]? = some idx
  read : readInfoAs 8 1 new = .ok g
  moved : Edited.Moved [] old new f g (m.place file) (m.symbol file)

theorem Linking.copy (h : Linking x d raw us m b opt i ps) {ms : List ByteArray}
    (members : archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms) {file idx : Nat} {new : ByteArray} {g : FileInfo}
    (slot : m.slots[file]? = some idx) (at_ : (d.request.regular ++ ms)[idx]? = some new) (read : readInfoAs 8 1 new = .ok g) :
    ∃ old f u, Copy x d raw us m file idx old new f g u := by
  have inside : file < raw.length := by rw [← h.same.length]; exact (List.getElem?_eq_some_iff.mp slot).choose
  obtain ⟨new',at',made,moved⟩ := h.same.same _ ⟨ms,members,rfl⟩ file _ idx (List.getElem?_eq_getElem inside) slot
  obtain rfl := Option.some.inj (at_.symm.trans at')
  obtain ⟨f,first⟩ := Edited.prepared_reads made read
  have len := h.reads.length_eq
  have both := List.forall₂_iff_get.mp h.reads
  have parsed : us[file]? = some us[file] := List.getElem?_eq_getElem (by omega)
  exact ⟨raw[file],f,us[file],⟨List.getElem?_eq_getElem inside,first⟩,parsed,
    by simpa using both.2 file (by omega) inside f first,slot,read,by have := moved f g first read; rwa [List.isEmpty_iff.mp h.unwrapped] at this⟩

/-- A section of the reference with contents is one of Bald's file. -/
theorem Copy.section {file idx old new f g} {u : Parsed σ} (c : Copy x d raw us m file idx old new f g u) {t : Objects.Section}
    (mt : t ∈ g.sections.toList) (lt : Edited.lasting t = true) : ∃ s ∈ f.sections.toList, Edited.lasting s = true ∧ t.index = m.place file s.index ∧
      f.sections[s.index]? = some s ∧ t.index + LinkIndex.stride * idx = m.section file s.index ∧ Real us (file,s.index) := by
  obtain ⟨s,ms,ls,eq⟩ := c.moved.onto t mt lt
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp ms
  rw [Array.getElem?_toList] at at_
  have same := Edited.read_sections c.holds.2 at_
  refine ⟨s,ms,ls,eq,by rw [same]; exact at_,?_,u,c.parsed,?_⟩
  · unfold Match.section
    rw [eq,List.getD_eq_getElem?_getD,c.slot]
    rfl
  · rw [same,c.reads.sections.length_eq]
    simpa using (Array.getElem?_eq_some_iff.mp at_).choose

theorem Linking.copied (h : Linking x d raw us m b opt i ps) {ms : List ByteArray} {xs : List Absolute}
    (members : archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms)
    (made : decodeWith d.request.regular ms opt d.reading = .ok (i,ps,xs)) {file : Nat} (here : file < us.length) :
    ∃ idx old new f g u, (d.request.regular ++ ms)[idx]? = some new ∧ Copy x d raw us m file idx old new f g u := by
  have len := h.reads.length_eq
  have slot : m.slots[file]? = some (m.slots[file]'(by rw [h.same.length]; omega)) := List.getElem?_eq_getElem _
  obtain ⟨new,there,_⟩ := h.same.same _ ⟨ms,members,rfl⟩ file _ _ (List.getElem?_eq_getElem (by omega)) slot
  obtain ⟨g,read⟩ := Sources.all_read made there
  obtain ⟨old,f,u,copy⟩ := h.copy members slot there read
  exact ⟨_,old,new,f,g,u,there,copy⟩

/-- The section of Bald's file that a part of the reference is. -/
structure PartHome (x : Settings) (d : Demand) (raw : List ByteArray) (us : List (Parsed σ)) (m : Match) (n : Place) (p : Part)
    (idx : Nat) (old new : ByteArray) (f g : FileInfo) (u : Parsed σ) (s t : Objects.Section) : Prop where
  copy : Copy x d raw us m n.1 idx old new f g u
  from_ : Sources.FromSection d.reading idx new g t p
  old : s ∈ f.sections.toList
  kept : Edited.lasting s = true
  at_ : f.sections[s.index]? = some s
  index : s.index = n.2
  place : t.index = m.place n.1 s.index

theorem PartHome.nonzero {n p idx old new f g} {u : Parsed σ} {s t} (seat : PartHome x d raw us m n p idx old new f g u s t) : n.2 ≠ 0 := by
  have := seat.kept
  unfold Edited.lasting at this
  simp only [Bool.and_eq_true,bne_iff_ne] at this
  rw [← seat.index]
  exact this.1.1.1

theorem reading_plain (d : Demand) : Targets.Static d.reading := by
  unfold Equivalence.Demand.reading
  cases d.mode <;> simp [Targets.Static]

theorem numbered {b : ByteArray} {f : FileInfo} (read : readInfoAs 8 1 b = .ok f) {s : Objects.Section} (mem : s ∈ f.sections.toList) :
    s.index < f.sections.size ∧ f.sections[s.index]? = some s ∧ f.sections.size < 2^32 := by
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp mem
  rw [Array.getElem?_toList] at at_
  have same := Edited.read_sections read at_
  have := (Array.getElem?_eq_some_iff.mp at_).choose
  exact ⟨by omega,by rw [same]; exact at_,(tables read).2.1⟩

/-- A part with the number of a real section is that section. -/
theorem Linking.seat (h : Linking x d raw us m b opt i ps) {ms : List ByteArray} {xs : List Absolute}
    (members : archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms)
    (made : decodeWith d.request.regular ms opt d.reading = .ok (i,ps,xs)) {p : Part} (mem : p ∈ ps) {n : Place} (real : Real us n)
    (is : p.block.id = m.section n.1 n.2) :
    ∃ idx old new f g u s t, (d.request.regular ++ ms)[idx]? = some new ∧ PartHome x d raw us m n p idx old new f g u s t := by
  obtain ⟨u,parsed,inside⟩ := real
  have len := h.reads.length_eq
  have here : n.1 < m.slots.length := by
    have := (List.getElem?_eq_some_iff.mp parsed).choose
    rw [h.same.length]; omega
  have slot : m.slots[n.1]? = some m.slots[n.1] := List.getElem?_eq_getElem here
  have getD : m.slots.getD n.1 0 = m.slots[n.1] := by rw [List.getD_eq_getElem?_getD,slot]; rfl
  unfold Match.section at is
  rw [getD] at is
  obtain ⟨old,at_⟩ : ∃ old, raw[n.1]? = some old := ⟨_,List.getElem?_eq_getElem (by rw [← h.same.length]; exact here)⟩
  obtain ⟨new,there,_⟩ := h.same.same _ ⟨ms,members,rfl⟩ n.1 old _ at_ slot
  obtain ⟨g,read⟩ := Sources.all_read made there
  obtain ⟨old,f,u',copy⟩ := h.copy members slot there read
  obtain rfl := Option.some.inj (parsed.symm.trans copy.parsed)
  -- The number of the section fits, since the file has it.
  have few : n.2 < f.sections.size := by rw [copy.reads.sections.length_eq] at inside; simpa using inside
  have small := h.same.small n.1 n.2 (Nat.lt_trans few (tables copy.holds.2).2.1)
  have low : m.place n.1 n.2 < LinkIndex.stride := by unfold LinkIndex.stride; omega
  rcases Sources.part_source (reading_plain d) made p mem with ⟨c,_,rfl⟩ | ⟨idx,new',g',t,member,from_⟩
  · exfalso
    simp only [commonPart,Common.defn] at is
    have := (LinkIndex.unique (by unfold LinkIndex.stride inputCommon; omega) low).mp is
    unfold inputCommon at this
    omega
  · have fits := numbered from_.read from_.here
    rw [from_.id] at is
    obtain ⟨rfl,same⟩ := (LinkIndex.unique (by unfold LinkIndex.stride; omega) low).mp is
    have member := List.mk_mem_indexed_iff_getElem?.mp member
    obtain rfl := Option.some.inj (there.symm.trans member)
    obtain rfl := Except.ok.inj (read.symm.trans from_.read)
    obtain ⟨s,ms',ls,eq,at_,_,_⟩ := copy.section from_.here from_.lasting
    have number := copy.moved.own s ms' ls n.2 (same.symm.trans eq)
    exact ⟨_,old,new,f,g,u,s,t,there,copy,from_,ms',ls,at_,number.symm,eq⟩

/-- The relocations of a section in the reference's copy use symbols that the relocations of Bald's section use. -/
theorem Copy.used {file idx old new f g} {u : Parsed σ} (c : Copy x d raw us m file idx old new f g u) {s t : Objects.Section}
    (ms : s ∈ f.sections.toList) (ls : Edited.lasting s = true) (mt : t ∈ g.sections.toList) (lt : Edited.lasting t = true) (loaded : t.flags &&& 2 ≠ 0)
    (same : t.index = m.place file s.index) {pos : Nat} (row : pos ∈ rowOffsets g t) (some_ : number new (pos+12) 4 ≠ 0)
    (inside : number new (pos+12) 4 < g.symbols.size) :
    ∃ q ∈ f.sections.toList, q.relocations = true ∧ q.info = s.index ∧ ∃ sym ∈ Edited.symbolsOf old q, sym ≠ 0 ∧ sym < f.symbols.size ∧
      number new (pos+12) 4 = m.symbol file sym := by
  obtain ⟨r,mr,at_⟩ := List.mem_flatMap.mp row
  obtain ⟨mr,info⟩ := List.mem_filter.mp mr
  simp only [Bool.and_eq_true,beq_iff_eq] at info
  obtain ⟨_,here,_⟩ := numbered c.read mt
  have aims : Edited.aims new g r = true := by
    unfold Edited.aims
    rw [info.1,here]
    have on : Edited.followed new g t = true := Edited.followed_of_scanned (by
      have : t.flags &&& 0x200082 ≠ 0 := fun zero => loaded (by
        have := congrArg (· &&& 2) zero
        simpa [Nat.and_assoc] using this)
      simp [Edited.scanned,this])
    simp [info.2,lt,on]
  have listed : number new (pos+12) 4 ∈ Edited.symbolsOf new r := by
    split at at_
    · rename_i kind
      obtain ⟨j,mj,rfl⟩ := List.mem_map.mp at_
      unfold Edited.symbolsOf
      rw [kind]
      exact List.mem_map.mpr ⟨j,mj,rfl⟩
    · cases at_
  obtain ⟨q,mq,aq,eq,sym,mem,left,few,eq'⟩ := (c.moved.follows rfl).uses r mr aims _ listed some_ inside
  unfold Edited.aims at aq
  simp only [Bool.and_eq_true] at aq
  exact ⟨q,mq,aq.1,c.moved.own s ms ls q.info (by rw [← eq,info.1,same]),sym,mem,left,few,eq'⟩

open private index_small from LinkReferenceTargets in
theorem sect_small {b : ByteArray} {f : FileInfo} {n : Nat} {s : Objects.Symbol} (read : readInfoAs 8 1 b = .ok f) (row : f.symbols[n]? = some s) :
    s.sect < LinkIndex.stride := index_small read row

/-- The number in the symbol table and its row in SHT_SYMTAB_SHNDX give the section that the reference reads. -/
theorem Copy.home {file idx old new f g} {u : Parsed σ} (c : Copy x d raw us m file idx old new f g u) {sym : Nat} {s : Objects.Symbol}
    (row : f.symbols[sym]? = some s) (low : s.sect < 2^32) :
    ∃ y v k, u.file.symbols.val[sym]? = some y ∧ v.val = sym ∧ u.file.sym_shndx v = .ok k ∧ index y k.val = s.sect := by
  obtain ⟨size,each⟩ := c.reads.symbols
  have : sym < u.file.symbols.val.length := by rw [size]; exact (Array.getElem?_eq_some_iff.mp row).choose
  obtain ⟨v,k,is,ran,eq⟩ := (each sym _ s (List.getElem?_eq_getElem this) row).sect
  refine ⟨_,v,k,List.getElem?_eq_getElem this,is,ran,?_⟩
  rw [eq,ite_eq_right (by unfold LinkIndex.inputLargeCommon; omega)]

/-- What the reference finds for a symbol is where Bald's table leads, if that is a section with a part. -/
theorem Linking.leads (h : Linking x d raw us m b opt i ps) {ms : List ByteArray} {xs : List Absolute}
    (members : archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms)
    (made : decodeWith d.request.regular ms opt d.reading = .ok (i,ps,xs)) {file idx old new f g} {u : Parsed σ}
    (c : Copy x d raw us m file idx old new f g u) (there : (d.request.regular ++ ms)[idx]? = some new)
    (sorted : ∀ sym, sym < g.symbols.size → orderedBindings g = true) {sym k : Nat} (few : sym < f.symbols.size)
    {t : Objects.Symbol} (at_ : g.symbols[m.symbol file sym]? = some t)
    (is : k = if t.binding = 0 then localKey idx (m.symbol file sym) else key t.name) {e : Defn} (found : oracle i k = some e)
    {p : Part} (mem : p ∈ ps) (whole : ¬Lost i ps p.block.id) (same : p.block.id = e.sectionId) {n : Place} (real : Real us n)
    (here : p.block.id = m.section n.1 n.2) : Leads us b file sym n := by
  obtain ⟨idx',old',new',f',g',u',s',t',there',seat⟩ := h.seat members made mem real here
  obtain ⟨s,row⟩ : ∃ s, f.symbols[sym]? = some s := ⟨_,Array.getElem?_eq_getElem few⟩
  obtain ⟨t₂,at₂,info,back⟩ := c.moved.symbol_home c.holds.2 row
  obtain rfl := Option.some.inj (at_.symm.trans at₂)
  have small := numbered seat.copy.read seat.from_.here
  by_cases loc : t.binding = 0
  · rw [ite_eq_left loc] at is
    subst is
    obtain ⟨rfl,_,_⟩ := Targets.local_defn (reading_plain d) made there c.read at_ found
    have wide : t.sect < LinkIndex.stride := sect_small c.read at_
    rw [seat.from_.id] at same
    obtain ⟨rfl,number⟩ := (LinkIndex.unique (by unfold LinkIndex.stride; omega) wide).mp (show t'.index + _ = t.sect + _ from same)
    -- The same number in the reference means the same file.
    have distinct := (List.nodup_append.mp h.same.distinct).1
    obtain ⟨in1,eq1⟩ := List.getElem?_eq_some_iff.mp c.slot
    obtain ⟨in2,eq2⟩ := List.getElem?_eq_some_iff.mp seat.copy.slot
    have one : n.1 = file := (List.Nodup.getElem_inj_iff distinct).mp (eq2.trans eq1.symm)
    obtain ⟨n1,n2⟩ := n
    dsimp only at one
    subst one
    have old_ := seat.copy.holds
    obtain rfl := Option.some.inj (c.holds.1.symm.trans old_.1)
    obtain rfl := Except.ok.inj (c.holds.2.symm.trans old_.2)
    obtain rfl := Option.some.inj (there.symm.trans there')
    obtain rfl := Except.ok.inj (c.read.symm.trans seat.copy.read)
    have sect := back ⟨t',by rw [← number]; exact small.2.1,seat.from_.lasting⟩
    have home : s.sect = n2 := (seat.copy.moved.own s' seat.old seat.kept s.sect (by rw [← sect,← number]; exact seat.place)).trans seat.index
    have := numbered seat.copy.holds.2 seat.old
    obtain ⟨y,v,k,here',is,ran,eq⟩ := c.home row (by rw [home,← (show s'.index = n2 from seat.index)]; omega)
    have binding : s.binding = 0 := by unfold Objects.Symbol.binding at loc ⊢; rw [← info]; exact loc
    have := (c.reads.globals ((c.moved.follows rfl).sorted (Nat.zero_lt_of_lt few) (sorted _ (Array.getElem?_eq_some_iff.mp at_).choose)) sym s row).mp binding
    have lead := Leads.own (b := b) c.parsed this here' is ran
    rwa [eq,home] at lead
  · rw [ite_eq_right loc] at is
    subst is
    have use : SameUse d raw m file sym t :=
      ⟨_,old,new,f,g,idx,⟨ms,members,rfl⟩,c.holds.1,c.slot,there,c.holds.2,c.read,few,at_⟩
    obtain ⟨g₀,global,found'⟩ := h.bound.names file sym t use loc
    rcases found' with found' | ⟨e',found',gone,_⟩
    case inr =>
      rw [found] at found'
      obtain rfl := Option.some.inj found'
      rcases gone with gone | ⟨_,_,gone⟩
      · exact absurd (same ▸ gone) whole
      · exact absurd same (gone p mem)
    have part : ∀ e', oracle i (key t.name) = some e' → (∀ q ∈ ps, q.block.id ≠ e'.sectionId) → False := fun e' found' none_ => by
      rw [found] at found'
      obtain rfl := Option.some.inj found'
      exact none_ p mem same
    unfold SameDefinition at found'
    split at found'
    case h_1 r def_ =>
      obtain ⟨e',found',u₂,y,v,k,parsed,row',is,ran,_,eq⟩ := found'
      rw [found] at found'
      obtain rfl := Option.some.inj found'
      have mine : p.block.id % LinkIndex.stride = t'.index := by
        rw [seat.from_.id]
        exact (LinkIndex.split (by unfold LinkIndex.stride; omega)).2
      rcases eq with ⟨eq,_⟩ | ⟨_,abs⟩
      case inr =>
        rw [← same,mine] at abs
        unfold inputAbs at abs
        omega
      have there₂ := (List.getElem?_eq_some_iff.mp parsed).choose
      obtain ⟨_,_,_,_,_,_,_,copy₂⟩ := h.copied members made there₂
      -- A reserved number stays, and no part has one.
      have low : index y k.val < 2^32 := by
        by_contra big
        rw [← same] at eq
        unfold Match.section at eq
        rw [copy₂.moved.fixed.2 _ (by omega)] at eq
        have top : index y k.val < LinkIndex.stride := by
          have := k.hBounds
          unfold index LinkIndex.stride
          split <;> scalar_tac
        have := (LinkIndex.split (s := index y k.val) (i := m.slots.getD r.file.val 0) top).2
        rw [← eq,mine] at this
        omega
      have len := h.reads.length_eq
      have here' := (List.getElem?_eq_some_iff.mp seat.copy.slot).choose
      have small₂ := h.same.small r.file.val _ low
      have small₁ : m.place n.1 n.2 < 2^32 := by rw [← seat.index,← seat.place]; omega
      obtain ⟨one,two⟩ := Match.same (List.nodup_append.mp h.same.distinct).1 (by rw [h.same.length]; omega) here' small₂ small₁
        (eq.symm.trans (same.symm.trans here))
      have lead := Leads.global (b := b) global def_ parsed row' is ran
      rw [one] at two
      rw [← seat.index] at two
      have := (seat.copy.moved.own s' seat.old seat.kept _ two).trans seat.index
      rwa [one,this] at lead
    case h_2 =>
      obtain ⟨e',found',_,_,eq,_⟩ := found'
      rw [found] at found'
      obtain rfl := Option.some.inj found'
      rw [← same,seat.from_.id] at eq
      have := (LinkIndex.unique (by unfold LinkIndex.stride; omega) (by unfold LinkIndex.stride LinkIndex.inputCommon; omega)).mp eq
      unfold LinkIndex.inputCommon at this
      omega
    case h_3 => obtain ⟨e',found',_,none_⟩ := found'; exact (part e' found' none_).elim
    case h_4 => exact (part e found (found' e found)).elim
    all_goals exact (part e found (found' e found).2).elim

/-- The object with the note for a build ID refers to nothing. -/
theorem Linking.noted (h : Linking x d raw us m b opt i ps) {ms : List ByteArray}
    (members : archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms) {idx : Nat} (note : m.note = some idx)
    {new : ByteArray} (there : (d.request.regular ++ ms)[idx]? = some new) {g : FileInfo} {t : Objects.Section} {p : Part}
    (from_ : Sources.FromSection d.reading idx new g t p) :
    (∀ a ∈ p.block.sites, a.key = none) ∧ p.block.markers = [] ∧ ∀ g ∈ p.block.object.sectionGroups, p.block.id ∉ g.sections := by
  obtain ⟨new',id,there',_,reads⟩ := h.same.identity _ ⟨ms,members,rfl⟩ idx note
  obtain rfl := Option.some.inj (there.symm.trans there')
  unfold LinkFinish.noteReads at reads
  rw [from_.read] at reads
  simp only [Bool.and_eq_true] at reads
  obtain ⟨⟨_,others⟩,one⟩ := reads
  obtain ⟨t₁,at_,one⟩ := (Option.any_eq_true _ _).mp one
  simp only [Bool.and_eq_true] at one
  have others (s : Objects.Section) (ms : s ∈ g.sections.toList) : s.index ≤ 1 ∨ s.flags &&& 2 = 0 ∧ s.kind ≠ 17 := by
    obtain ⟨k,lt,eq⟩ := List.getElem_of_mem ms
    have := Array.all_eq_true.mp others k (by simpa using lt)
    rw [show g.sections[k]'(by simpa using lt) = s from by simpa using eq] at this
    simpa using this
  have positive : t.index ≠ 0 := by
    have := from_.lasting
    unfold Edited.lasting at this
    simp only [Bool.and_eq_true,bne_iff_ne] at this
    exact this.1.1.1
  have is : t.index = 1 := by
    rcases others t from_.here with low | ⟨off,_⟩
    · omega
    · exact absurd off from_.loaded
  have same : t = t₁ := by
    have := (numbered from_.read from_.here).2.1
    rw [is,at_] at this
    exact (Option.some.inj this).symm
  subst same
  have none_ : rowOffsets g t = [] := by
    have empty : tablesFor g t = [] := by simpa using one.1.2
    unfold rowOffsets
    rw [show offsetsOf (tablesFor g t) = [] by rw [empty]; rfl]
  refine ⟨fun a ma => ?_,?_,fun s ms inside => ?_⟩
  · cases named : a.key with
    | none => rfl
    | some k =>
      obtain ⟨pos,mem,_⟩ := (from_.sites a ma).2 k named
      rw [none_] at mem; cases mem
  · refine List.eq_nil_iff_forall_not_mem.mpr fun k mk => ?_
    obtain ⟨pos,mem,_⟩ := from_.markers k mk
    rw [none_] at mem; cases mem
  · obtain ⟨w,mw,kind,_⟩ := from_.groups s ms
    rcases others w mw with low | ⟨_,no⟩
    · have := input_extent from_.read mw (by omega)
      have eq := (numbered from_.read mw).2.1
      rw [show w.index = t.index by omega,(numbered from_.read from_.here).2.1] at eq
      obtain rfl := Option.some.inj eq
      have := one.1.1.1.1
      rw [kind] at this
      cases this
    · exact no kind

/-- A selected part that refers to something is a section of a file of Bald. -/
theorem Linking.source (h : Linking x d raw us m b opt i ps) {ms : List ByteArray} {xs : List Absolute}
    (members : archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms)
    (made : decodeWith d.request.regular ms opt d.reading = .ok (i,ps,xs)) {gc : Bool} {start : Defn} {q : Part} (mem : q ∈ ps)
    (chosen : belongs (Broken.rooted gc opt i ps start) q.block = true)
    (refers : (∃ a ∈ q.block.sites, a.key ≠ none) ∨ q.block.markers ≠ [] ∨ ∃ g ∈ q.block.object.sectionGroups, q.block.id ∈ g.sections) :
    ∃ a, Real us a ∧ q.block.id = m.section a.1 a.2 := by
  rcases Sources.part_source (reading_plain d) made q mem with ⟨c,_,rfl⟩ | ⟨idx,new,g,t,member,from_⟩
  · rcases refers with ⟨a,ma,_⟩ | ne | ⟨g,mg,_⟩
    · cases ma
    · exact absurd rfl ne
    · cases mg
  simp only [belongs,decide_eq_true_eq] at chosen
  rcases (h.same.selected idx).mp (List.mem_map.mpr ⟨_,chosen.1,from_.slot⟩) with slot | note
  · obtain ⟨file,here,eq⟩ := List.getElem_of_mem slot
    have len := h.reads.length_eq
    obtain ⟨idx',old,new',f,g',u,there,copy⟩ := h.copied members made (file := file) (by rw [h.same.length] at here; omega)
    obtain rfl : idx = idx' := Option.some.inj ((by rw [List.getElem?_eq_getElem here,eq] : m.slots[file]? = some idx).symm.trans copy.slot)
    obtain rfl := Option.some.inj ((List.mk_mem_indexed_iff_getElem?.mp member).symm.trans there)
    obtain rfl := Except.ok.inj (from_.read.symm.trans copy.read)
    obtain ⟨s,_,_,_,_,is,real⟩ := copy.section from_.here from_.lasting
    exact ⟨_,real,from_.id.trans is⟩
  · obtain ⟨none_,empty,alone⟩ := h.noted members note (List.mk_mem_indexed_iff_getElem?.mp member) from_
    rcases refers with ⟨a,ma,ne⟩ | ne | ⟨g,mg,inside⟩
    · exact absurd (none_ a ma) ne
    · exact absurd empty ne
    · exact absurd inside (alone g mg)

/-- Every edge of the reference between two parts is a path in Bald's tables. -/
theorem Linking.followed (h : Linking x d raw us m b opt i ps) {edges : Place → Place → Prop} (holds : Follows raw us b edges) {gc : Bool} {start : Defn}
    {q p : Part} (mq : q ∈ ps) (mp : p ∈ ps) (plain : q.block.unwind = false) (code : p.block.unwind = false) (whole : ¬Lost i ps p.block.id)
    (chosen : belongs (Broken.rooted gc opt i ps start) q.block = true)
    (bare : ∀ a old f s, Holds raw a old f → s ∈ f.sections.toList → Edited.lasting s = true → s.flags &&& 2 ≠ 0 → ∀ n, Edited.called old f s = some n → ¬Equivalence.Traced n)
    (edge : (q.block.id,p.block.id) ∈ LinkPlan.edges (Broken.rooted gc opt i ps start) (winners i).find) {n : Place} (real : Real us n)
    (here : p.block.id = m.section n.1 n.2) : ∃ a, Real us a ∧ q.block.id = m.section a.1 a.2 ∧ Relation.ReflTransGen edges a n := by
  obtain ⟨ms,xs,members,made⟩ := h.decoded.read
  have nonzero : n.2 ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,seat⟩ := h.seat members made mp real here
    exact seat.nonzero
  have ids := (Targets.read (reading_plain d) made).ids
  have one {p q : Part} (mp : p ∈ ps) (mq : q ∈ ps) (same : p.block.id = q.block.id) : p = q :=
    (List.nodup_map_iff_inj_on (List.Nodup.of_map _ ids)).mp ids p mp q mq same
  have part {b : Block} (mem : b ∈ selected (Broken.rooted gc opt i ps start)) (same : b.id = q.block.id) : b = q.block := by
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp (show b ∈ ps.map Part.block from (List.mem_filter.mp mem).1)
    rw [one mr mq same]
  have found {k : Nat} {e : Defn} (win : (winners i).find k = some e) : oracle i k = some e := by
    simpa [winners,lookup_oracle] using win
  -- A relocation of the section, whether it has a field or not.
  have uses {a : Place} (ra : Real us a) (at_ : q.block.id = m.section a.1 a.2) {k : Nat} {e : Defn} (win : oracle i k = some e)
      (same : p.block.id = e.sectionId)
      (row : ∀ idx new g t, Sources.FromSection d.reading idx new g t q → ∃ pos ∈ rowOffsets g t, Sources.Uses idx new g pos k) :
      Relation.ReflTransGen edges a n := by
    obtain ⟨idx,old,new,f,g,u,s,t,there,seat⟩ := h.seat members made mq ra at_
    obtain ⟨pos,mr,some_,sym,at₁,is⟩ := row _ _ _ _ seat.from_
    have few := (Array.getElem?_eq_some_iff.mp at₁).choose
    obtain ⟨r,mr',rel,info,num,mn,left,few',eq⟩ := seat.copy.used seat.old seat.kept seat.from_.here seat.from_.lasting seat.from_.loaded seat.place mr some_ few
    rw [eq] at at₁ is
    have lead := h.leads members made seat.copy there seat.from_.sorted few' at₁ is win mp whole same real here
    have keep : Edited.keeps old new f g s t = true := by
      obtain ⟨t₂,at₂,_,keep⟩ := seat.copy.moved.kept s seat.old seat.kept
      obtain rfl : t = t₂ := by
        have := (numbered seat.copy.read seat.from_.here).2.1
        rw [seat.place,at₂] at this
        exact (Option.some.inj this).symm
      exact keep
    unfold Edited.keeps at keep
    simp only [Bool.and_eq_true,beq_iff_eq] at keep
    have frame : Edited.unwinds new g t = false := by
      obtain ⟨md,made_,_,called⟩ := seat.from_.named
      have strings := Sources.names_of (reading_plain d) made_
      unfold Edited.unwinds
      rw [strings,Option.any_some,show 64*t.index = t.index*64 from Nat.mul_comm ..,called]
      exact seat.from_.unwind.symm.trans plain
    have := holds.uses a.1 old f r s n seat.copy.holds mr' rel seat.old info (by rw [← keep.1.1.1.2]; exact seat.from_.loaded)
      (keep.1.2.symm.trans frame) (bare _ _ _ _ seat.copy.holds seat.old seat.kept (by rw [← keep.1.1.1.2]; exact seat.from_.loaded)) num mn left lead real nonzero
    rw [show s.index = a.2 from seat.index] at this
    exact .single this
  rcases List.mem_append.mp edge with edge | edge
  · obtain ⟨b,mb,edge⟩ := List.mem_flatMap.mp edge
    obtain ⟨a,site,edge⟩ := List.mem_filterMap.mp edge
    obtain ⟨e,win,edge⟩ := Option.bind_eq_some_iff.mp edge
    obtain ⟨k,named,win⟩ := Option.bind_eq_some_iff.mp win
    have edge : b.edge a e = (q.block.id,p.block.id) := Option.some.inj edge
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp (show b ∈ ps.map Part.block from (List.mem_filter.mp mb).1)
    have owner : a.owner = r.block.id := ((Targets.read (reading_plain d) made).parts r mr).2 a site |>.2.owner
    unfold Block.edge at edge
    split at edge
    · rename_i unwind
      simp only [Prod.mk.injEq] at edge
      -- The end of such an edge is an unwind record.
      rw [one mr mp (owner.symm.trans edge.2)] at unwind
      rw [code] at unwind
      cases unwind
    simp only [Prod.mk.injEq] at edge
    obtain rfl := one mr mq (owner.symm.trans edge.1)
    obtain ⟨o,ra,at_⟩ := h.source members made mr chosen (.inl ⟨a,site,by rw [named]; simp⟩)
    exact ⟨o,ra,at_,uses ra at_ (found win) edge.2.symm fun _ _ _ _ from_ => (from_.sites a site).2 k named⟩
  rcases List.mem_append.mp edge with edge | edge
  · obtain ⟨b,mb,k,mk,e,win,same,at_end⟩ := marker_edge.mp edge
    obtain rfl := part mb same
    obtain ⟨a,ra,at_⟩ := h.source members made mq chosen (.inr (.inl (List.ne_nil_of_mem mk)))
    exact ⟨a,ra,at_,uses ra at_ (found win) at_end.symm fun _ _ _ _ from_ => from_.markers k mk⟩
  rcases List.mem_append.mp edge with edge | edge
  · obtain ⟨b,mb,g₀,mg,inside,same,at_end⟩ := group_edge.mp edge
    obtain rfl := part mb same
    obtain ⟨a,ra,at_⟩ := h.source members made mq chosen (.inr (.inr ⟨g₀,mg,inside⟩))
    refine ⟨a,ra,at_,?_⟩
    obtain ⟨idx,old,new,f,g,u,s,t,there,seat⟩ := h.seat members made mq ra at_
    obtain ⟨idx',old',new',f',g',u',s',t',there',seat'⟩ := h.seat members made mp real here
    obtain ⟨w,mw,kind,eq,within⟩ := seat.from_.groups g₀ mg
    rw [eq] at inside at_end
    obtain ⟨n₁,m₁,is₁⟩ := List.mem_map.mp inside
    obtain ⟨n₂,m₂,is₂⟩ := List.mem_map.mp at_end
    have few₁ := numbered seat.copy.read seat.from_.here
    have few₂ := numbered seat'.copy.read seat'.from_.here
    have low₁ := within n₁ m₁
    have low₂ := within n₂ m₂
    rw [seat.from_.id] at is₁
    rw [seat'.from_.id] at is₂
    obtain ⟨-,rfl⟩ := (LinkIndex.unique (by unfold LinkIndex.stride; omega) (by unfold LinkIndex.stride; omega)).mp is₁
    obtain ⟨same_,rfl⟩ := (LinkIndex.unique (by unfold LinkIndex.stride; omega) (by unfold LinkIndex.stride; omega)).mp is₂
    subst same_
    -- Both are in the same file of Bald.
    have distinct := (List.nodup_append.mp h.same.distinct).1
    obtain ⟨in1,eq1⟩ := List.getElem?_eq_some_iff.mp seat.copy.slot
    obtain ⟨in2,eq2⟩ := List.getElem?_eq_some_iff.mp seat'.copy.slot
    have file : n.1 = a.1 := (List.Nodup.getElem_inj_iff distinct).mp (eq2.trans eq1.symm)
    obtain ⟨n1,n2⟩ := n
    obtain ⟨a1,a2⟩ := a
    dsimp only at file
    subst file
    have second := seat'.copy.holds
    obtain rfl := Option.some.inj (seat.copy.holds.1.symm.trans second.1)
    obtain rfl := Except.ok.inj (seat.copy.holds.2.symm.trans second.2)
    obtain rfl := Option.some.inj (there.symm.trans there')
    obtain rfl := Except.ok.inj (seat.copy.read.symm.trans seat'.copy.read)
    have contents : Edited.lasting w = true := by
      have some_ : (w.index != 0) = true := bne_iff_ne.mpr (by
        have := (input_extent seat.copy.read mw (by omega)).1; omega)
      unfold Edited.lasting Objects.Section.relocations
      rw [kind,some_]
      decide
    obtain ⟨s₁,ms₁,l₁,k₁,p₁,o₁,mo₁,e₁⟩ := seat.copy.moved.grouped seat.copy.holds.2 seat.copy.read mw contents kind m₁ ⟨t,few₁.2.1,seat.from_.lasting⟩
    obtain ⟨s₂,ms₂,_,k₂,p₂,o₂,mo₂,e₂⟩ := seat.copy.moved.grouped seat.copy.holds.2 seat.copy.read mw contents kind m₂ ⟨t',few₂.2.1,seat'.from_.lasting⟩
    obtain rfl := Edited.read_single seat.copy.holds.2 ms₂ ms₁ (seat.copy.moved.own s₁ ms₁ l₁ s₂.index (p₂.symm.trans p₁))
    have r₁ := seat.copy.moved.own s seat.old seat.kept o₁ (e₁.symm.trans seat.place)
    have r₂ := seat.copy.moved.own s' seat'.old seat'.kept o₂ (e₂.symm.trans seat'.place)
    have path := holds.group n1 old f s₂ seat.copy.holds ms₂ k₂ o₁ mo₁ o₂ mo₂
    rwa [r₁,r₂,show s.index = a2 from seat.index,show s'.index = n2 from seat'.index] at path
  · obtain ⟨b,mb,link,same⟩ := ordered_edge.mp edge
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp (show b ∈ ps.map Part.block from (List.mem_filter.mp mb).1)
    obtain rfl := one mr mp same
    obtain ⟨idx,old,new,f,g,u,s,t,there,seat⟩ := h.seat members made mr real here
    rw [seat.from_.order] at link
    unfold orderedOwner at link
    split at link
    · cases link
    rename_i follows
    simp only [Bool.or_eq_true,beq_iff_eq,not_or] at follows
    have link := Option.some.inj link
    have here' := (numbered seat.copy.read seat.from_.here).2.1
    obtain ⟨t₂,at₂,_,keep⟩ := seat.copy.moved.kept s seat.old seat.kept
    rw [seat.place,at₂] at here'
    obtain rfl := Option.some.inj here'
    unfold Edited.keeps at keep
    simp only [Bool.and_eq_true,beq_iff_eq] at keep
    have flags := keep.1.1.1.2
    have linked := ((seat.copy.moved.follows rfl).sections s seat.old seat.kept _ at₂).2 (by rw [← flags]; exact follows.1)
    have narrow : s.link < 2^32 := by
      obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp seat.old
      have size := seat.copy.reads.sections.length_eq
      have lt := (List.getElem?_eq_some_iff.mp at_).choose
      have both := (List.forall₂_iff_get.mp seat.copy.reads.sections).2 k (by omega) lt
      have eq := both.link
      rw [List.get_eq_getElem,List.get_eq_getElem,(List.getElem?_eq_some_iff.mp at_).choose_spec] at eq
      rw [← eq]
      have := (u.file.sections.val[k]'(by omega)).sh_link.hBounds
      simpa using this
    have low := seat.copy.moved.small s.link narrow
    rw [← linked] at low
    -- The owner is a part, so it is a section with contents.
    rcases Sources.part_source (reading_plain d) made q mq with ⟨c,_,rfl⟩ | ⟨idx',new',g',o,member,from_⟩
    · exfalso
      simp only [commonPart,Common.defn] at link
      have := (LinkIndex.unique (by unfold LinkIndex.stride; omega) (by unfold LinkIndex.stride inputCommon; omega)).mp link
      unfold inputCommon at this
      omega
    have few := numbered from_.read from_.here
    rw [from_.id] at link
    obtain ⟨rfl,owner⟩ := (LinkIndex.unique (by unfold LinkIndex.stride; omega) (by unfold LinkIndex.stride; omega)).mp link
    obtain rfl := Option.some.inj ((List.mk_mem_indexed_iff_getElem?.mp member).symm.trans there)
    obtain rfl := Except.ok.inj (from_.read.symm.trans seat.copy.read)
    obtain ⟨w,mw,lw,eq,_,is,real'⟩ := seat.copy.section from_.here from_.lasting
    have number := seat.copy.moved.own w mw lw s.link (by rw [← linked,owner,eq])
    refine ⟨(n.1,w.index),real',from_.id.trans is,.single ?_⟩
    have := holds.ordered n.1 old f s seat.copy.holds seat.old (by rw [← flags]; exact follows.1) fun zero => follows.2 (by
      rw [linked,zero]; exact seat.copy.moved.fixed.1)
    rwa [number,show s.index = n.2 from seat.index] at this

#print axioms Linking.followed
end BaldStage
