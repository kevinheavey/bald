import LiveJoin
import GraphEdges
import LateMarks

/-! Stage 82: the edges that the drain follows, as `Marking` wants them. `Agrees` lists what stages 79 and 81 have to say about the parsed files. -/
namespace BaldStage
open LinkObjects LinkReference Relr.Elf Relr.Elf.Objects
open bald_gc_closure (GcGraphView)
open GraphEdges ScanSection GcExpand
variable {σ : Type} [bald_output_apply_types.Foreign σ] {τ : Type} [bald_gc_closure.Foreign τ] [bald_gc_closure.Calls τ]

abbrev GcFile (τ : Type) [bald_gc_closure.Foreign τ] := bald_gc_closure.bald_input_types.ObjectFile (σ := τ)
abbrev GcFileId := bald_gc_closure.bald_input_types.FileId
abbrev GcSection := bald_gc_closure.bald_input_types.InputSectionId

def spot (s : GcSection) : Place := (s.file.val,s.section.val)

/-- The parsed file that section GC reads says the same as the bytes. -/
structure Agrees (obj : GcFile τ) (old : ByteArray) (f : FileInfo) : Prop where
  count : obj.sections.val.length = f.sections.size
  symbols : obj.symbols.val.length = f.symbols.size
  sound : ScanRows.Sound obj
  /-- Symbol 0 names nothing. -/
  first : SymbolEdge.target obj 0 = none
  rows : ∀ (si : Aeneas.Std.Usize) table rs, bald_gc_closure.bald_input_types.ObjectFile.relas_for obj si = .ok (.Ok table) → ScanSection.Reads table rs → ∀ sym,
    sym ≠ 0 → ((∃ r ∈ rs, ScanRows.symbolOf r = sym) ↔
      ∃ q ∈ f.sections.toList, q.relocations = true ∧ q.info = si.val ∧ sym ∈ Edited.symbolsOf old q)
  facts : ∀ (si : Aeneas.Std.Usize) s, f.sections[si.val]? = some s → ∃ k : ScanRows.Facts,
    bald_gc_closure.bald_gc_section_scan.section_facts obj si = .ok (k.pinned,k.frames,k.sframe) ∧
    (k.frames = true ↔ Edited.unwinds old f s = true ∨ ∃ w, Edited.called old f s = some w ∧ (LinkReserved.ascii ".eh_frame.").isPrefixOf w = true) ∧
    (k.sframe = true ↔ Edited.called old f s = some (LinkReserved.ascii ".sframe"))
  readable : ∀ (si : Nat) s, f.sections[si]? = some s → (GraphEdges.Readable obj si ↔ Edited.scanned s = true)

variable {raw : List ByteArray} {us : List (Parsed σ)} {b : Binding σ}

/-- One file in the tables of the drain. `Leads` is what stage 81 says about a symbol. -/
structure Tabled1 (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ) (graph : GcGraphView) (file : GcFileId) (old : ByteArray) (f : FileInfo)
    (obj : GcFile τ) (goes : Nat → Option GcSection) (rows : List (Set Nat)) (fin : Findings) : Prop where
  prepared : ∃ words c g targets, graph.files.val[file.val]? = some g ∧ graph.targets.val[file.val]? = some targets ∧
    Prepared obj words c g targets goes rows fin
  agrees : Agrees obj old f
  leads : ∀ sym w t, SymbolEdge.target obj sym = some w → Word file goes w t → Leads us b file.val sym (spot t) ∧ Solid raw (spot t)
  found : ∀ sym n, Leads us b file.val sym n → Real us n → ∃ w t, SymbolEdge.target obj sym = some w ∧ Word file goes w t ∧ spot t = n
  /-- A zero terminator of .eh_frame has no relocation. -/
  frames : ∀ (si : Aeneas.Std.Usize) s, f.sections[si.val]? = some s →
    (Edited.unwinds old f s = true ∨ ∃ w, Edited.called old f s = some w ∧ (LinkReserved.ascii ".eh_frame.").isPrefixOf w = true) →
      rowOf rows fin si.val = ∅

/-- No relocation changes a table of relocations, symbols or names. The reference refuses such an object if it takes part. -/
def Fixed (raw : List ByteArray) : Prop :=
  ∀ file old f, Holds raw file old f → ∀ q ∈ f.sections.toList, q.relocations = true → ∀ s ∈ f.sections.toList, q.info = s.index →
    Edited.scanned s = true → Edited.lasting s = true

/-- The tables of the drain for a whole link. -/
structure Graphed (τ : Type) [bald_gc_closure.Foreign τ] [bald_gc_closure.Calls τ] (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ)
    (graph : GcGraphView) : Prop where
  files : ∀ file : GcFileId, file.val < graph.files.val.length → ∃ old f, Holds raw file.val old f ∧
    ∃ (obj : GcFile τ) (goes : Nat → Option GcSection) (rows : List (Set Nat)) (fin : Findings), Tabled1 raw us b graph file old f obj goes rows fin
  count : graph.files.val.length = raw.length
  few : raw.length < 2^32
  /-- The ring leads from each member of a group to all others, and nowhere else. -/
  rings : ∀ file old f t, Holds raw file old f → t ∈ f.sections.toList → t.kind = 17 → ∀ x ∈ groupMembers old t, ∀ y ∈ groupMembers old t,
    Relation.ReflTransGen (fun a n => ∃ s t, spot s = a ∧ spot t = n ∧ sibling graph s = some t) (file,x) (file,y)
  sibling : ∀ s t, sibling graph s = some t → ∃ old f g, Holds raw s.file.val old f ∧ g ∈ f.sections.toList ∧ g.kind = 17 ∧
    s.section.val ∈ groupMembers old g ∧ t.section.val ∈ groupMembers old g ∧ t.file = s.file

/-- The drain follows this edge. -/
def Drained (graph : GcGraphView) (a n : Place) : Prop := ∃ s t, spot s = a ∧ spot t = n ∧ t ∈ leads graph s

variable {graph : GcGraphView}

private theorem fileOf {k : Nat} (small : k < 2^32) : ∃ x : GcFileId, x.val = k := ⟨⟨BitVec.ofNat 32 k⟩,Nat.mod_eq_of_lt small⟩

private theorem sectionOf_ (file : GcFileId) {k : Nat} (small : k < 2^32) : ∃ x : GcSection, x.file = file ∧ x.section.val = k :=
  ⟨⟨file,⟨BitVec.ofNat 32 k⟩⟩,rfl,Nat.mod_eq_of_lt small⟩

/-- The scan notes a word for each symbol that the relocations of an ordinary section use. -/
theorem Tabled1.noted {file : GcFileId} {old : ByteArray} {f : FileInfo} {obj : GcFile τ} {goes : Nat → Option GcSection} {rows : List (Set Nat)}
    {fin : Findings} (tab : Tabled1 raw us b graph file old f obj goes rows fin) (read : readInfoAs 8 1 old = .ok f) {q s : Objects.Section}
    (mq : q ∈ f.sections.toList) (rel : q.relocations = true) (ms : s ∈ f.sections.toList) (info : q.info = s.index) (loaded : s.flags &&& 2 ≠ 0)
    (plain : Edited.unwinds old f s = false) (bare : ∀ w, Edited.called old f s = some w → ¬Equivalence.Traced w) {sym : Nat}
    (mem : sym ∈ Edited.symbolsOf old q) (some_ : sym ≠ 0) {w : Nat} (target : SymbolEdge.target obj sym = some w) : w ∈ rowOf rows fin s.index := by
  have low := numbered read ms
  obtain ⟨si,si_⟩ : ∃ si : Aeneas.Std.Usize, si.val = s.index := ⟨Aeneas.Std.UScalar.cast .Usize (⟨BitVec.ofNat 32 s.index⟩ : Aeneas.Std.U32),by
    rw [Aeneas.Std.U32.cast_Usize_val_eq]; exact Nat.mod_eq_of_lt (by omega)⟩
  obtain ⟨words,c,g,targets,graph1,graph2,made⟩ := tab.prepared
  obtain ⟨k,facts,frames,trace⟩ := tab.agrees.facts si s (by rw [si_]; exact low.2.1)
  have plain' : k.frames = false := by
    rw [Bool.eq_false_iff]
    intro yes
    rcases frames.mp yes with yes | ⟨w,called,yes⟩
    · rw [plain] at yes; cases yes
    · exact bare w called (.inr yes)
  have trace' : k.sframe = false := by
    rw [Bool.eq_false_iff]
    intro yes
    exact bare _ (trace.mp yes) (.inl rfl)
  have on : Edited.scanned s = true := by
    have : s.flags &&& 0x200082 ≠ 0 := fun zero => loaded (by
      have := congrArg (· &&& 2) zero
      simpa [Nat.and_assoc] using this)
    simp [Edited.scanned,this]
  have row := ordinary_row made.scanned si (by rw [si_,tab.agrees.count]; exact low.1) facts plain'
  rw [ite_eq_left ⟨(tab.agrees.readable _ s (by rw [si_]; exact low.2.1)).mpr on,trace'⟩] at row
  obtain ⟨table,rs,loads,reads,row⟩ := row
  obtain ⟨r,mr,sym_⟩ := (tab.agrees.rows si table rs loads reads sym some_).mpr ⟨q,mq,rel,by rw [info,si_],mem⟩
  rw [← si_,row]
  exact ⟨r,mr,by rw [sym_]; exact target⟩

/-- Each word that the scan notes comes from a relocation for an ordinary section. -/
theorem Tabled1.source {file : GcFileId} {old : ByteArray} {f : FileInfo} {obj : GcFile τ} {goes : Nat → Option GcSection} {rows : List (Set Nat)}
    {fin : Findings} (tab : Tabled1 raw us b graph file old f obj goes rows fin) (read : readInfoAs 8 1 old = .ok f) {n w : Nat}
    (inside : n < f.sections.size) (mem : w ∈ rowOf rows fin n) : (2^31 ≤ w → obj.first_global.val ≤ w - 2^31 ∧ SymbolEdge.target obj (w - 2^31) = some w) ∧
      ∃ s q sym y, f.sections[n]? = some s ∧ s ∈ f.sections.toList ∧ s.index = n ∧ q ∈ f.sections.toList ∧ q.relocations = true ∧ q.info = s.index ∧
        Edited.scanned s = true ∧ Edited.unwinds old f s = false ∧ sym ∈ Edited.symbolsOf old q ∧ sym ≠ 0 ∧ f.symbols[sym]? = some y ∧
        SymbolEdge.target obj sym = some w := by
  obtain ⟨words,c,g,targets,graph1,graph2,made⟩ := tab.prepared
  let sec := f.sections[n]
  have at_ : f.sections[n]? = some sec := Array.getElem?_eq_getElem inside
  have number : sec.index = n := Edited.read_sections read at_
  have ms : sec ∈ f.sections.toList := by simp [sec]
  have few := (numbered read ms).2.2
  obtain ⟨si,si_⟩ : ∃ si : Aeneas.Std.Usize, si.val = n := ⟨Aeneas.Std.UScalar.cast .Usize (⟨BitVec.ofNat 32 n⟩ : Aeneas.Std.U32),by
    rw [Aeneas.Std.U32.cast_Usize_val_eq]; exact Nat.mod_eq_of_lt (by omega)⟩
  obtain ⟨k,facts,frames,trace⟩ := tab.agrees.facts si sec (by rw [si_]; exact at_)
  have empty (none_ : rowOf rows fin n = ∅) : False := by
    rw [none_] at mem
    exact mem
  cases frame : k.frames with
  | true => exact (empty (by rw [← si_]; exact tab.frames si sec (by rw [si_]; exact at_) (frames.mp frame))).elim
  | false =>
  have row := ordinary_row made.scanned si (by rw [si_,tab.agrees.count]; exact inside) facts frame
  rw [si_] at row
  split at row
  case isFalse => exact (empty row).elim
  rename_i reads
  obtain ⟨table,rs,loads,decoded,row⟩ := row
  rw [row] at mem
  obtain ⟨r,mr,target⟩ := mem
  have some_ : ScanRows.symbolOf r ≠ 0 := by
    intro zero
    rw [zero,tab.agrees.first] at target
    cases target
  obtain ⟨q,mq,rel,info,used⟩ := (tab.agrees.rows si table rs loads decoded _ some_).mp ⟨r,mr,rfl⟩
  have on := (tab.agrees.readable _ sec at_).mp reads.1
  have plain : Edited.unwinds old f sec = false := by
    rw [Bool.eq_false_iff]
    intro yes
    rw [frames.mpr (.inl yes)] at frame
    cases frame
  obtain ⟨y,row_⟩ : ∃ y, f.symbols[ScanRows.symbolOf r]? = some y := by
    refine ⟨_,Array.getElem?_eq_getElem ?_⟩
    rw [← tab.agrees.symbols]
    by_contra far
    unfold SymbolEdge.target at target
    rw [ite_eq_left (Nat.le_of_not_lt far)] at target
    cases target
  exact ⟨word_known tab.agrees.sound target,sec,q,_,y,at_,ms,number,mq,rel,by rw [info,si_,number],on,plain,used,some_,row_,target⟩

theorem Graphed.uses (h : Graphed τ raw us b graph) {file : Nat} {old : ByteArray} {f : FileInfo} {q s : Objects.Section} {n : Place}
    (holds : Holds raw file old f) (mq : q ∈ f.sections.toList) (rel : q.relocations = true) (ms : s ∈ f.sections.toList) (info : q.info = s.index)
    (loaded : s.flags &&& 2 ≠ 0) (plain : Edited.unwinds old f s = false) (bare : ∀ w, Edited.called old f s = some w → ¬Equivalence.Traced w)
    {sym : Nat} (mem : sym ∈ Edited.symbolsOf old q) (some_ : sym ≠ 0) (lead : Leads us b file sym n) (real : Real us n) :
    Drained graph (file,s.index) n := by
  have here := (List.getElem?_eq_some_iff.mp holds.1).choose
  have few := h.few
  obtain ⟨fi,rfl⟩ := fileOf (k := file) (by omega)
  obtain ⟨old',f',holds',obj,goes,rows,fin,tab⟩ := h.files fi (by rw [h.count]; exact here)
  obtain ⟨rfl,rfl⟩ := holds.same holds'
  have low := numbered holds.2 ms
  obtain ⟨sec,rfl,is⟩ := sectionOf_ fi (k := s.index) (by omega)
  obtain ⟨words,c,g,targets,graph1,graph2,made⟩ := tab.prepared
  obtain ⟨w,t,target,word,at_⟩ := tab.found sym n lead real
  refine ⟨sec,t,by rw [spot,is],at_,List.mem_append_left _ ?_⟩
  exact (edges_lead graph1 graph2 made (by rw [tab.agrees.count,is]; exact low.1)
    (fun w mw => (tab.source holds.2 (by rw [is]; exact low.1) mw).1) t).mpr
      ⟨w,by rw [is]; exact tab.noted holds.2 mq rel ms info loaded plain bare mem some_ target,word⟩

private theorem outside {s : GcSection} (none_ : graph.files.val[s.file.val]? = none) : edgesOf graph s = [] := by
  unfold edgesOf; rw [none_]

theorem Graphed.edge (h : Graphed τ raw us b graph) (fixed : Fixed raw) {a n : Place} (step : Drained graph a n) : Edge raw us b a n := by
  obtain ⟨s,t,rfl,rfl,mem⟩ := step
  rcases List.mem_append.mp mem with mem | mem
  case inr =>
    obtain ⟨old,f,g,holds,mg,kind,mx,my,same⟩ := h.sibling s t (by simpa using mem)
    unfold spot
    rw [same]
    exact .group holds mg kind mx my
  by_cases here : s.file.val < graph.files.val.length
  case neg => rw [outside (List.getElem?_eq_none (Nat.le_of_not_lt here))] at mem; cases mem
  obtain ⟨old,f,holds,obj,goes,rows,fin,tab⟩ := h.files s.file here
  obtain ⟨words,c,g,targets,graph1,graph2,made⟩ := tab.prepared
  by_cases inside : s.section.val < obj.sections.val.length
  case neg =>
    exfalso
    have size : g.offsets.val.length = obj.sections.val.length + 1 := made.offsets_length
    have : edgesOf graph s = [] := by
      unfold edgesOf
      rw [graph1]
      simp only
      rw [show g.offsets.val[s.section.val+1]! = default from getElem!_neg _ _ (by omega)]
      simp [List.slice]
    rw [this] at mem
    cases mem
  have inside' := inside
  rw [tab.agrees.count] at inside'
  obtain ⟨w,mw,word⟩ := (edges_lead graph1 graph2 made inside (fun w mw => (tab.source holds.2 inside' mw).1) t).mp mem
  obtain ⟨_,sec,q,sym,y,_,ms,number,mq,rel,info,on,plain,used,some_,row,target⟩ := tab.source holds.2 inside' mw
  obtain ⟨lead,solid⟩ := tab.leads _ w t target word
  have := Edge.use holds mq rel ms (fixed _ _ _ holds q mq rel sec ms info on) info (Edited.followed_of_scanned on) plain used some_ row (.defined lead solid)
  rwa [number] at this

theorem spot_inj {s t : GcSection} (h : spot s = spot t) : s = t := by
  obtain ⟨a,c⟩ := s
  obtain ⟨a',c'⟩ := t
  simp only [spot,Prod.mk.injEq] at h
  obtain ⟨one,two⟩ := h
  obtain rfl : a = a' := Aeneas.Std.UScalar.eq_of_val_eq one
  obtain rfl : c = c' := Aeneas.Std.UScalar.eq_of_val_eq two
  rfl

open bald_gc_closure.bald_gc_unwind (ArmedFdeGroup)
open ChaseWaiting (Kept)

/-- The edges that wait for a section to be live: from an owner to what describes it, and from code that uses `__start_x`. An unwind record adds
none, since the ones in this claim name only their function. `named` says which sections kept metadata names. -/
structure Waits (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ) (groups : List ArmedFdeGroup) (named : GcSection → GcSection → Prop) :
    Prop where
  edge : ∀ s t, Kept groups s t ∨ named s t → Edge raw us b (spot s) (spot t)
  ordered : ∀ file old f s, Holds raw file old f → s ∈ f.sections.toList → s.flags &&& 0x80 ≠ 0 → s.link ≠ 0 →
    ∃ a t, spot a = (file,s.link) ∧ spot t = (file,s.index) ∧ Kept groups a t
  marked : ∀ file old f q s sym y g x stop n old' f' s', Holds raw file old f → q ∈ f.sections.toList → q.relocations = true →
    s ∈ f.sections.toList → q.info = s.index → s.flags &&& 2 ≠ 0 → Edited.unwinds old f s = false →
    (∀ w, Edited.called old f s = some w → ¬Equivalence.Traced w) → sym ∈ Edited.symbolsOf old q → sym ≠ 0 →
    f.symbols[sym]? = some y → y.binding ≠ 0 → Edited.base y.name = Edited.base (SectionBounds.spelling x stop) →
    b.of us file sym = some g → Open g.def → sectionIdentifier x = true → Shows raw n old' f' s' x → b.dropped n.1 n.2 ≠ true →
      ∃ a t, spot a = (file,s.index) ∧ spot t = n ∧ Kept groups a t

/-- All edges that the marking follows. -/
def Follow (graph : GcGraphView) (groups : List ArmedFdeGroup) (named : GcSection → GcSection → Prop) (s t : GcSection) : Prop :=
  (Kept groups s t ∨ t ∈ leads graph s) ∨ named s t

/-- The tables are as `Marking` says if the marks are the least set of [the marking](MarkOrder.lean), and if the lists that start it are as stated. -/
theorem Graphed.marking (h : Graphed τ raw us b graph) (fixed : Fixed raw) {groups : List ArmedFdeGroup} {named : GcSection → GcSection → Prop}
    (waits : Waits raw us b groups named) {first marks : Set GcSection} {words : List (List Nat)} {collectable : Place → Prop} {live : Nat → Nat → Bool}
    (least : marks = LateMarks.Least (fun s t => Kept groups s t ∨ t ∈ leads graph s) (fun m => {t | ∃ s ∈ m, named s t}) first)
    (origin : ∀ s ∈ first, Origin raw us b words (spot s))
    (asked : ∀ file old f sym y n, Holds raw file old f → f.symbols[sym]? = some y → y.binding ≠ 0 →
      (∃ w ∈ words, Edited.base y.name = Edited.base w) → Leads us b file sym n → Real us n → b.dropped n.1 n.2 ≠ true → ∃ s ∈ first, spot s = n)
    (pinned : ∀ n old f s called, Shows raw n old f s called → b.dropped n.1 n.2 ≠ true →
      (s.flags &&& 0x200000 ≠ 0 ∨ s.kind = 7 ∧ s.flags = 2 ∨ (LinkArrays.family called).isSome ∨ startup called s.flags = true) → ∃ s ∈ first, spot s = n)
    (swept : Swept (Loaded raw) (Dead (fun n => b.dropped n.1 n.2 = true) collectable (fun n => ∃ s ∈ marks, spot s = n) (Describes raw)) us live)
    (loaded : ∀ n old f s called, Shows raw n old f s called → Edited.unwinds old f s = false → ¬Equivalence.Traced called → collectable n) :
    Marking raw us b words {n | ∃ s ∈ first, spot s = n} (fun a n => ∃ s t, spot s = a ∧ spot t = n ∧ Follow graph groups named s t) collectable live := by
  have path (s : GcSection) (n : Place) : Relation.ReflTransGen (fun a n => ∃ s t, spot s = a ∧ spot t = n ∧ Follow graph groups named s t) (spot s) n ↔
      ∃ t, spot t = n ∧ Relation.ReflTransGen (Follow graph groups named) s t := by
    constructor
    · intro way
      induction way with
      | refl => exact ⟨s,rfl,.refl⟩
      | tail _ edge ih =>
        obtain ⟨t,rfl,before⟩ := ih
        obtain ⟨t',u,same,rfl,step⟩ := edge
        obtain rfl := spot_inj same
        exact ⟨u,rfl,before.tail step⟩
    · rintro ⟨t,rfl,way⟩
      exact way.lift spot fun s t step => ⟨s,t,rfl,rfl,step⟩
  have marked : Marked {n | ∃ s ∈ first, spot s = n} (fun a n => ∃ s t, spot s = a ∧ spot t = n ∧ Follow graph groups named s t) =
      fun n => ∃ s ∈ marks, spot s = n := by
    funext n
    rw [least,LateMarks.least_reached]
    refine propext ⟨?_,?_⟩
    · rintro ⟨_,⟨s,root,rfl⟩,way⟩
      obtain ⟨t,rfl,inner⟩ := (path s n).mp way
      exact ⟨t,⟨s,root,inner⟩,rfl⟩
    · rintro ⟨t,⟨s,root,way⟩,rfl⟩
      exact ⟨spot s,⟨s,root,rfl⟩,(path s _).mpr ⟨t,rfl,way⟩⟩
  have keep {a n : Place} (h : ∃ s t, spot s = a ∧ spot t = n ∧ Kept groups s t) :
      ∃ s t, spot s = a ∧ spot t = n ∧ Follow graph groups named s t := by
    obtain ⟨s,t,one,two,kept⟩ := h; exact ⟨s,t,one,two,.inl (.inl kept)⟩
  have lead {a n : Place} (h : Drained graph a n) : ∃ s t, spot s = a ∧ spot t = n ∧ Follow graph groups named s t := by
    obtain ⟨s,t,one,two,kept⟩ := h; exact ⟨s,t,one,two,.inl (.inr kept)⟩
  refine ⟨⟨?_,?_,?_⟩,⟨asked,pinned,?_⟩,?_,?_,by rw [marked]; exact swept,loaded⟩
  · intro file old f q s n holds mq rel ms info on plain bare sym mem some_ way real
    exact lead (h.uses holds mq rel ms info on plain bare mem some_ way real)
  · intro file old f t holds mt kind x mx y my
    refine (h.rings file old f t holds mt kind x mx y my).lift id fun a n step => ?_
    obtain ⟨s,t,one,two,next⟩ := step
    exact lead ⟨s,t,one,two,List.mem_append_right _ (by simp [next])⟩
  · exact fun file old f s holds ms order some_ => keep (waits.ordered file old f s holds ms order some_)
  · exact fun file old f q s sym y g x stop n old' f' s' holds mq rel ms info on plain bare mem some_ row global spelled bound open_ word shows safe =>
      keep (waits.marked file old f q s sym y g x stop n old' f' s' holds mq rel ms info on plain bare mem some_ row global spelled bound open_ word shows safe)
  · rintro a n ⟨s,t,rfl,rfl,(kept | way) | name_⟩
    · exact waits.edge s t (.inl kept)
    · exact h.edge fixed ⟨s,t,rfl,rfl,way⟩
    · exact waits.edge s t (.inr name_)
  · rintro n ⟨s,root,rfl⟩
    exact origin s root

#print axioms Graphed.marking
#print axioms Graphed.uses
#print axioms Graphed.edge

end BaldStage
