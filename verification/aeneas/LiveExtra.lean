import LiveRoots

/-! Stage 82: Bald keeps nothing but what GNU ld keeps. Each edge and each root of Bald's tables comes from a relocation, a group, a section header
or a name of the command, and `LinkReference.Spared` follows the same ones in the copies that the reference reads. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference Relr.Elf Relr.Elf.Objects
open LinkResolve hiding Demand
variable {σ : Type} [Foreign σ]

/-- The section exists in its file, and it is no table of relocations, symbols or names. -/
def Solid (raw : List ByteArray) (n : Place) : Prop :=
  ∃ old f s, Holds raw n.1 old f ∧ s ∈ f.sections.toList ∧ s.index = n.2 ∧ Edited.lasting s = true

/-- A symbol of Bald's file leads to this section, or selects it, as `__start_x` does. -/
inductive Refers (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ) (file sym : Nat) (y : Objects.Symbol) (n : Place) : Prop
  | defined : Leads us b file sym n → Solid raw n → Refers raw us b file sym y n
  | bound {old f s called stop} : y.binding ≠ 0 → Shows raw n old f s called → Edited.lasting s = true →
      Edited.base y.name = Edited.base (SectionBounds.spelling called stop) → Refers raw us b file sym y n

/-- What an edge of Bald's tables comes from. -/
inductive Edge (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ) : Place → Place → Prop
  | use {file old f q s sym y n} : Holds raw file old f → q ∈ f.sections.toList → q.relocations = true → s ∈ f.sections.toList →
      Edited.lasting s = true → q.info = s.index → Edited.followed old f s = true → Edited.unwinds old f s = false → sym ∈ Edited.symbolsOf old q →
      sym ≠ 0 → f.symbols[sym]? = some y → Refers raw us b file sym y n → Edge raw us b (file,s.index) n
  | group {file old f t x y} : Holds raw file old f → t ∈ f.sections.toList → t.kind = 17 → x ∈ groupMembers old t →
      y ∈ groupMembers old t → Edge raw us b (file,x) (file,y)
  | ordered {file old f s} : Holds raw file old f → s ∈ f.sections.toList → Edited.lasting s = true → s.flags &&& 0x80 ≠ 0 →
      Solid raw (file,s.link) → Edge raw us b (file,s.link) (file,s.index)

/-- Why Bald starts at a section. `words` are the names that the command asks for. -/
inductive Origin (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ) (words : List (List Nat)) (n : Place) : Prop
  | word {w file old f sym y} : w ∈ words ++ ["_init","_fini"].map LinkReserved.ascii → Holds raw file old f → f.symbols[sym]? = some y →
      y.binding ≠ 0 → Edited.base y.name = Edited.base w → Refers raw us b file sym y n → Origin raw us b words n
  | asked {old f s called stop} : Shows raw n old f s called → Edited.lasting s = true → SectionBounds.spelling called stop ∈ words →
      Origin raw us b words n
  | named {old f s called} : Holds raw n.1 old f → s ∈ f.sections.toList → s.index = n.2 → Edited.lasting s = true →
      Edited.called old f s = some called → Spared.keepName called = true → Origin raw us b words n
  | retained {old f s} : Holds raw n.1 old f → s ∈ f.sections.toList → s.index = n.2 → Edited.lasting s = true →
      (s.flags &&& 0x200000 ≠ 0 ∨ s.kind = 7 ∧ s.flags &&& 0x200 = 0) → Origin raw us b words n

variable {x : Settings} {d : Demand} {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ} {opt : LinkOptions}
  {i : Input} {ps : List Part}

theorem Holds.same {file old old' f f'} (one : Holds raw file old f) (two : Holds raw file old' f') : old = old' ∧ f = f' := by
  obtain rfl := Option.some.inj (one.1.symm.trans two.1)
  exact ⟨rfl,Except.ok.inj (one.2.symm.trans two.2)⟩

/-- A file of Bald in the copy that the reference reads. -/
theorem Linking.file (h : Linking x d raw us m b opt i ps) {ms : List ByteArray} {xs : List Absolute}
    (members : archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms)
    (made : decodeWith d.request.regular ms opt d.reading = .ok (i,ps,xs)) {file : Nat} {old : ByteArray} {f : FileInfo} (here : Holds raw file old f) :
    ∃ idx new g u, (d.request.regular ++ ms)[idx]? = some new ∧ Copy x d raw us m file idx old new f g u ∧
      some idx ∈ (select i).map Object.fileSlot := by
  have len := h.reads.length_eq
  obtain ⟨idx,old',new,f',g,u,there,copy⟩ := h.copied members made (file := file) (by
    have := (List.getElem?_eq_some_iff.mp here.1).choose; omega)
  obtain ⟨rfl,rfl⟩ := here.same copy.holds
  exact ⟨idx,new,g,u,there,copy,(h.same.selected idx).mpr (.inl (List.mem_of_getElem? copy.slot))⟩

/-- The files of Bald are tidy as well, since the reference refuses the copies otherwise. -/
theorem Linking.tidy (h : Linking x d raw us m b opt i ps) {ms : List ByteArray} {xs : List Absolute}
    (members : archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms)
    (made : decodeWith d.request.regular ms opt d.reading = .ok (i,ps,xs)) {file : Nat} {old : ByteArray} {f : FileInfo} (here : Holds raw file old f) :
    singleGroups old f = true ∧ Edited.steady f = true ∧ tablesLoaded old f = true := by
  obtain ⟨_,_,_,_,there,c,chosen⟩ := h.file members made here
  rw [← Bool.and_eq_true,← Bool.and_eq_true,← Bool.and_assoc]
  exact ((c.moved.follows rfl).tidy (Sources.selected_sorted (reading_plain d) made there chosen c.read).2)

/-- No relocation changes a table of relocations, symbols or names, if section GC follows it. -/
def Fixed (raw : List ByteArray) : Prop :=
  ∀ file old f, Holds raw file old f → ∀ q ∈ f.sections.toList, q.relocations = true → ∀ s ∈ f.sections.toList, q.info = s.index →
    Edited.scanned s = true → Edited.lasting s = true

theorem Linking.fixed (h : Linking x d raw us m b opt i ps) : Fixed raw := by
  intro file old f holds q _ _ s ms _ on
  obtain ⟨_,_,members,made⟩ := h.decoded.read
  exact Edited.steady_scanned (h.tidy members made holds).2.1 ms on

/-- A section of Bald's file in that copy. -/
theorem Copy.new {file idx old new f g} {u : Parsed σ} (c : Copy x d raw us m file idx old new f g u) {s : Objects.Section}
    (ms : s ∈ f.sections.toList) (ls : Edited.lasting s = true) : ∃ t ∈ g.sections.toList, g.sections[m.place file s.index]? = some t ∧
      t.index = m.place file s.index ∧ m.section file s.index = t.index + LinkIndex.stride * idx ∧ t.flags = s.flags ∧ t.kind = s.kind ∧
      Edited.unwinds new g t = Edited.unwinds old f s ∧ Edited.called new g t = Edited.called old f s := by
  obtain ⟨t,at_,is,keep⟩ := c.moved.kept s ms ls
  unfold Edited.keeps at keep
  simp only [Bool.and_eq_true,beq_iff_eq] at keep
  obtain ⟨⟨⟨⟨⟨_,kind⟩,flags⟩,_⟩,frame⟩,_⟩ := keep
  refine ⟨t,?_,at_,is,?_,flags,kind,frame,((c.moved.follows rfl).sections s ms ls t at_).1⟩
  · rw [← Array.getElem?_toList] at at_; exact List.mem_of_getElem? at_
  · unfold Match.section
    rw [is,List.getD_eq_getElem?_getD,c.slot]
    rfl

/-- The copy still uses the symbol for the section, but for one that a shorter TLS access does not need. -/
theorem Copy.still {file idx old new f g} {u : Parsed σ} (c : Copy x d raw us m file idx old new f g u) {q s : Objects.Section}
    (mq : q ∈ f.sections.toList) (rel : q.relocations = true) (ms : s ∈ f.sections.toList) (ls : Edited.lasting s = true)
    (info : q.info = s.index) (aim : Edited.followed old f s = true) {sym : Nat} {y : Objects.Symbol}
    (mem : sym ∈ Edited.symbolsOf old q) (some_ : sym ≠ 0) (row : f.symbols[sym]? = some y) :
    Edited.threaded y = true ∧ (s.flags &&& 2 ≠ 0 ∧ s.flags &&& 4 ≠ 0) ∨ ∃ r ∈ g.sections.toList, r.relocations = true ∧ r.info = m.place file s.index ∧
      m.symbol file sym ∈ Edited.symbolsOf new r ∧ m.symbol file sym ≠ 0 := by
  have here := (numbered c.holds.2 ms).2.1
  have aims : Edited.aims old f q = true := by
    unfold Edited.aims
    rw [info,here]
    simp [rel,ls,aim]
  rcases (c.moved.follows rfl).used q mq aims sym mem some_ y row with ⟨thread,code⟩ | ⟨r,mr,ar,eq,mn,left⟩
  · unfold Edited.coded at code
    rw [info,here] at code
    exact .inl ⟨thread,by simpa using code⟩
  · unfold Edited.aims at ar
    rw [Bool.and_eq_true] at ar
    exact .inr ⟨r,mr,ar.1,by rw [eq,info],mn,left⟩

/-- What a symbol of Bald's file stands for is what the symbol of the copy stands for. -/
theorem Linking.means (h : Linking x d raw us m b opt i ps) {ms : List ByteArray} {xs : List Absolute}
    (members : archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms)
    (made : decodeWith d.request.regular ms opt d.reading = .ok (i,ps,xs)) {file idx old new f g} {u : Parsed σ}
    (c : Copy x d raw us m file idx old new f g u) (there : (d.request.regular ++ ms)[idx]? = some new)
    (chosen : some idx ∈ (select i).map Object.fileSlot) {sym : Nat} {y : Objects.Symbol} (row : f.symbols[sym]? = some y) {n : Place}
    (stands : Refers raw us b file sym y n) : ∃ z, g.symbols[m.symbol file sym]? = some z ∧ Edited.threaded z = Edited.threaded y ∧
      Spared.Means (d.request.regular ++ ms) i ps idx z (m.section n.1 n.2) := by
  obtain ⟨z,at_,cases_⟩ := c.moved.symbols sym y row
  have thread := ((c.moved.follows rfl).symbols sym y z row at_).1
  refine ⟨z,at_,thread,?_⟩
  obtain ⟨info,sect⟩ : z.info = y.info ∧ (y.sect = 0 ∨ Edited.Lasts f y.sect → z.sect = m.place file y.sect) := by
    rcases cases_ with ⟨info,_,_,sect⟩ | ⟨no,_⟩
    · exact ⟨info,sect⟩
    · rw [Edited.untouched] at no; cases no
  have binding : z.binding = y.binding := by unfold Objects.Symbol.binding; rw [info]
  have sorted := (c.moved.follows rfl).sorted (Nat.zero_lt_of_lt (Array.getElem?_eq_some_iff.mp row).choose) ((Sources.selected_sorted (reading_plain d) made there chosen c.read).1 _ (Array.getElem?_eq_some_iff.mp at_).choose)
  have first := c.reads.globals sorted sym y row
  cases stands with
  | bound global shows ls spelled =>
    obtain ⟨idx',new',g',u',there',c',_⟩ := h.file members made shows.holds
    obtain ⟨t,mt,_,_,is,_,_,_,called⟩ := c'.new shows.here ls
    rw [shows.index] at is
    exact .bound ⟨⟨idx',there',is⟩,c'.read,mt⟩ (called.trans shows.named)
      (by rw [(c.moved.names rfl sym y z ⟨row,global⟩ at_).1,spelled])
  | defined leads solid =>
  obtain ⟨old',f',s',holds',ms',is',ls'⟩ := solid
  have few := numbered holds'.2 ms'
  cases leads with
  | own parsed low x_ v_ ran =>
    rename_i u' x' v k
    obtain rfl := Option.some.inj (c.parsed.symm.trans parsed)
    have loc := first.mpr low
    obtain ⟨v',k',is,ran',eq⟩ := (c.reads.symbols.2 sym _ y x_ row).sect
    obtain rfl : v = v' := Aeneas.Std.UScalar.eq_of_val_eq (v_.trans is.symm)
    obtain rfl : k = k' := by simpa using ran.symm.trans ran'
    dsimp only at is'
    have home : y.sect = index x' k.val := by
      split at eq
      · unfold LinkIndex.inputCommon at eq; omega
      · exact eq.symm
    have := Spared.Means.here (files := d.request.regular ++ ms) (i := i) (ps := ps) (slot := idx) (sym := z) (binding.trans loc)
    rw [sect (.inr (.inr ⟨s',by
      obtain ⟨rfl,rfl⟩ := holds'.same c.holds
      rw [home,← is']; exact ⟨few.2.1,rfl,ls'⟩⟩)),home] at this
    unfold Match.section
    rw [List.getD_eq_getElem?_getD,c.slot]
    exact this
  | global bound def_ parsed x_ v_ ran =>
    rename_i g₀ r u' x' v k
    have loud : z.binding ≠ 0 := by
      rw [binding]
      intro loc
      have low := first.mp loc
      unfold Binding.of at bound
      rw [c.parsed] at bound
      simp [low] at bound
    have use : SameUse d raw m file sym z := ⟨_,old,new,f,g,idx,⟨ms,members,rfl⟩,c.holds.1,c.slot,there,c.holds.2,c.read,
      (Array.getElem?_eq_some_iff.mp row).choose,at_⟩
    obtain ⟨g',bound',named⟩ := h.bound.names file sym z use loud
    obtain rfl := Option.some.inj (bound.symm.trans bound')
    rw [def_] at named
    -- Whichever definition the symbol of Bald stands for, its section is this one.
    have home {e : Defn} (stands : StandsFor us m r e) : e.sectionId = m.section r.file.val (index x' k.val) := by
      obtain ⟨u₂,x₂,v₂,k₂,parsed',row',is₂,ran',_,where_⟩ := stands
      obtain rfl := Option.some.inj (parsed.symm.trans parsed')
      obtain rfl := Option.some.inj (x_.symm.trans row')
      obtain rfl : v = v₂ := Aeneas.Std.UScalar.eq_of_val_eq (v_.trans is₂.symm)
      obtain rfl : k = k₂ := by simpa using ran.symm.trans ran'
      rcases where_ with ⟨eq,_⟩ | ⟨abs,_⟩
      · exact eq
      · dsimp only at is'; unfold inputAbs at abs; omega
    rcases named with ⟨e,win,stands⟩ | ⟨t,win,lost,rest⟩
    · have := Spared.Means.global (files := d.request.regular ++ ms) (ps := ps) (slot := idx) loud win
      rwa [home stands] at this
    · obtain ⟨e,⟨⟨o,mo,me⟩,same,remains⟩,stands,_⟩ := rest r rfl
      have := Spared.Means.passed (files := d.request.regular ++ ms) (slot := idx) loud win lost mo me same remains
      rwa [home stands] at this

/-- Bald's section is one that GNU ld keeps, or it is a table that belongs to the same group as one. -/
def Held (raw : List ByteArray) (m : Match) (keeps : Nat → Prop) (n : Place) : Prop :=
  ∃ c, Solid raw (n.1,c) ∧ keeps (m.section n.1 c) ∧ (c = n.2 ∨ ¬Solid raw n ∧ ∃ old f t, Holds raw n.1 old f ∧ t ∈ f.sections.toList ∧
    t.kind = 17 ∧ c ∈ groupMembers old t ∧ n.2 ∈ groupMembers old t)

theorem Held.solid {keeps : Nat → Prop} {n : Place} (h : Held raw m keeps n) (solid : Solid raw n) : keeps (m.section n.1 n.2) := by
  obtain ⟨c,_,kept,rfl | ⟨no,_⟩⟩ := h
  · exact kept
  · exact absurd solid no

theorem Held.of {keeps : Nat → Prop} {n : Place} (solid : Solid raw n) (kept : keeps (m.section n.1 n.2)) : Held raw m keeps n :=
  ⟨n.2,solid,kept,.inl rfl⟩

theorem Refers.solid {file sym y n} (h : Refers raw us b file sym y n) : Solid raw n := by
  cases h with
  | defined _ solid => exact solid
  | bound _ shows ls _ => exact ⟨_,_,_,shows.holds,shows.here,shows.index,ls⟩

/-- Bald keeps only what GNU ld keeps. -/
theorem Linking.extra (h : Linking x d raw us m b opt i ps)
    {roots : Set Place} {edges : Place → Place → Prop} (starts : ∀ n ∈ roots, Origin raw us b (Spared.words opt) n)
    (from_ : ∀ a n, edges a n → Edge raw us b a n) {ms : List ByteArray}
    (members : archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms) (live : List Part) {p : Part} (mem : p ∈ ps)
    {n : Place} (real : Real us n) (here : p.block.id = m.section n.1 n.2) (marked : Marked roots edges n) :
    Spared.Keeps (d.request.regular ++ ms) i ps (Spared.words opt) live p.block.id := by
  obtain ⟨ms',xs,members',made⟩ := h.decoded.read
  cases members.symm.trans members'
  obtain ⟨r,root,path⟩ := marked
  let keeps := Spared.Keeps (d.request.regular ++ ms) i ps (Spared.words opt) live
  have all : ∀ n, Relation.ReflTransGen edges r n → Held raw m keeps n := by
    intro n path
    induction path with
    | refl =>
      cases starts r root with
      | @word w file old f sym y mw holds row global spelled stands =>
        obtain ⟨idx,new,g,u,there,c,chosen⟩ := h.file members made holds
        obtain ⟨z,at_,_,means⟩ := h.means members made c there chosen row stands
        obtain ⟨z',at',info,_⟩ := c.moved.symbol_home c.holds.2 row
        cases at_.symm.trans at'
        exact .of stands.solid (.root (.word mw there c.read at_ (by unfold Objects.Symbol.binding at global ⊢; rwa [info])
          (by rw [(c.moved.names rfl sym y z ⟨row,global⟩ at_).1,spelled]) means))
      | asked shows ls spelled =>
        obtain ⟨idx,new,g,u,there,c,_⟩ := h.file members made shows.holds
        obtain ⟨t,mt,_,_,is,_,_,_,called⟩ := c.new shows.here ls
        rw [shows.index] at is
        exact .of ⟨_,_,_,shows.holds,shows.here,shows.index,ls⟩ (.root (.bound ⟨⟨idx,there,is⟩,c.read,mt⟩ (called.trans shows.named) spelled))
      | named holds ms_ index ls named name_ =>
        obtain ⟨idx,new,g,u,there,c,_⟩ := h.file members made holds
        obtain ⟨t,mt,_,_,is,_,_,_,called⟩ := c.new ms_ ls
        rw [index] at is
        exact .of ⟨_,_,_,holds,ms_,index,ls⟩ (.root (.named ⟨⟨idx,there,is⟩,c.read,mt⟩ (called.trans named) name_))
      | retained holds ms_ index ls keep =>
        obtain ⟨idx,new,g,u,there,c,_⟩ := h.file members made holds
        obtain ⟨t,mt,_,_,is,flags,kind,_,_⟩ := c.new ms_ ls
        rw [index] at is
        exact .of ⟨_,_,_,holds,ms_,index,ls⟩ (.root (.retained ⟨⟨idx,there,is⟩,c.read,mt⟩ (by rw [flags,kind]; exact keep)))
    | @tail a n _ edge ih =>
      cases from_ _ _ edge with
      | @use file old f q s sym y _ holds mq rel ms_ ls info on frame mn some_ row stands =>
        have kept := ih.solid ⟨old,f,s,holds,ms_,rfl,ls⟩
        obtain ⟨idx,new,g,u,there,c,chosen⟩ := h.file members made holds
        obtain ⟨z,at_,thread,means⟩ := h.means members made c there chosen row stands
        obtain ⟨t,mt,_,index,is,flags,kind,frame',called⟩ := c.new ms_ ls
        rw [show m.section (file,s.index).1 (file,s.index).2 = _ from is] at kept
        rcases c.still mq rel ms_ ls info on mn some_ row with ⟨thread',code⟩ | ⟨r,mr,rel',eq,mn',left⟩
        · exact .of stands.solid (.next kept (.thread there c.read mt (by rw [flags]; exact code.1) (by rw [flags]; exact code.2) at_ (thread.trans thread') means))
        · exact .of stands.solid (.next kept (.use there c.read mr rel' mt (eq.trans index.symm) (by unfold Edited.followed Edited.scanned at on ⊢; rwa [flags,kind,called]) (frame'.trans frame)
            mn' left at_ means))
      | @group file old f t x y holds mt kind mx my =>
        -- Some section of the group stays.
        obtain ⟨e,solid,kept,me⟩ : ∃ e, Solid raw (file,e) ∧ keeps (m.section file e) ∧ e ∈ groupMembers old t := by
          obtain ⟨e,solid,kept,rfl | ⟨_,old',f',t',holds',mt',kind',me,mx'⟩⟩ := ih
          · exact ⟨_,solid,kept,mx⟩
          · obtain ⟨rfl,rfl⟩ := holds.same holds'
            obtain ⟨_,_,_,_,there,c,chosen⟩ := h.file members made holds
            have single := h.tidy members made holds
            obtain rfl := singleGroups_sound single.1 mt mt' kind kind' mx mx'
            exact ⟨e,solid,kept,me⟩
        by_cases target : Solid raw (file,y)
        case neg => exact ⟨e,solid,kept,.inr ⟨target,old,f,t,holds,mt,kind,me,my⟩⟩
        refine .of target ?_
        obtain ⟨idx,new,g,u,there,c,_⟩ := h.file members made holds
        have contents : Edited.lasting t = true := by
          have some_ : (t.index != 0) = true := bne_iff_ne.mpr (by
            have := (input_extent holds.2 mt (by omega)).1; omega)
          unfold Edited.lasting Objects.Section.relocations
          rw [kind,some_]
          decide
        obtain ⟨t',mt',at_,_,_,_,kind',_⟩ := c.new mt contents
        have group := c.moved.groups t mt contents kind t' at_
        have member {e : Nat} (solid : Solid raw (file,e)) (me : e ∈ groupMembers old t) :
            m.place file e ∈ groupMembers new t' ∧ m.section file e = m.place file e + LinkIndex.stride * idx := by
          obtain ⟨_,_,s,holds',ms_,is,ls⟩ := solid
          obtain ⟨rfl,rfl⟩ := holds.same holds'
          obtain ⟨j,mj,rfl⟩ := List.mem_map.mp me
          have eq := (group.members j (List.mem_range.mp mj)).1 s (by have := (numbered holds.2 ms_).2.1; rwa [show s.index = _ from is] at this) is ls
          refine ⟨?_,?_⟩
          · unfold groupMembers
            rw [group.size]
            exact List.mem_map.mpr ⟨j,mj,eq⟩
          · unfold Match.section
            rw [List.getD_eq_getElem?_getD,c.slot]
            rfl
        obtain ⟨one,is⟩ := member solid me
        obtain ⟨two,is'⟩ := member target my
        rw [is] at kept
        show keeps (m.section file y)
        rw [is']
        exact .next kept (.group there c.read mt' (kind'.trans kind) one two)
      | @ordered file old f s holds ms_ ls order owner =>
        have kept := ih.solid owner
        obtain ⟨idx,new,g,u,there,c,_⟩ := h.file members made holds
        obtain ⟨t,mt,at_,_,is,flags,_⟩ := c.new ms_ ls
        have link := ((c.moved.follows rfl).sections s ms_ ls t at_).2 order
        have is' : m.section file s.link = t.link + LinkIndex.stride * idx := by
          unfold Match.section
          rw [List.getD_eq_getElem?_getD,c.slot,link]
          rfl
        refine .of ⟨old,f,s,holds,ms_,rfl,ls⟩ ?_
        show keeps (m.section file s.index)
        rw [is]
        have kept : keeps (m.section file s.link) := kept
        rw [is'] at kept
        exact .next kept (.ordered there c.read mt (by rw [flags]; exact order))
  obtain ⟨_,old,new,f,g,u,s,t,_,seat⟩ := h.seat members made mem real here
  rw [here]
  exact (all n path).solid ⟨old,f,s,seat.copy.holds,seat.old,seat.index,seat.kept⟩

#print axioms Linking.fixed
#print axioms Linking.extra
end BaldStage
