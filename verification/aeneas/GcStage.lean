import LiveJoin
import GraphEdges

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
  readable : ∀ (si : Nat) s, f.sections[si]? = some s → (GraphEdges.Readable obj si ↔ Edited.followed s = true)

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
    Edited.followed s = true → Edited.lasting s = true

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
  let si := Aeneas.Std.UScalar.cast .Usize (show Aeneas.Std.U32 from sec.section)
  have si_ : si.val = s.index := by simp only [si,Aeneas.Std.U32.cast_Usize_val_eq]; exact is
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
  have on : Edited.followed s = true := by
    have : s.flags &&& 0x200082 ≠ 0 := fun zero => loaded (by
      have := congrArg (· &&& 2) zero
      simpa [Nat.and_assoc] using this)
    simp [Edited.followed,this]
  have inside : sec.section.val < obj.sections.val.length := by rw [tab.agrees.count,is]; exact low.1
  have row := ordinary_row made.scanned si (by rw [si_,← is]; exact inside) facts plain'
  rw [ite_eq_left ⟨(tab.agrees.readable _ s (by rw [si_]; exact low.2.1)).mpr on,trace'⟩] at row
  obtain ⟨table,rs,loads,reads,row⟩ := row
  obtain ⟨r,mr,sym_⟩ := (tab.agrees.rows si table rs loads reads sym some_).mpr ⟨q,mq,rel,by rw [info,si_],mem⟩
  obtain ⟨w,t,target,word,at_⟩ := tab.found sym n lead real
  refine ⟨sec,t,by rw [spot,is],at_,List.mem_append_left _ ?_⟩
  have eq : sec.section.val = si.val := by rw [si_,is]
  refine (edges_lead graph1 graph2 made inside (fun w mw high => ?_) t).mpr ⟨w,?_,word⟩
  · rw [eq,row] at mw
    obtain ⟨r,_,target⟩ := mw
    exact word_known tab.agrees.sound target high
  · rw [eq,row]
    exact ⟨r,mr,by rw [sym_]; exact target⟩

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
  let si := Aeneas.Std.UScalar.cast .Usize (show Aeneas.Std.U32 from s.section)
  have si_ : si.val = s.section.val := by simp only [si,Aeneas.Std.U32.cast_Usize_val_eq]
  rw [tab.agrees.count] at inside
  let sec := f.sections[s.section.val]
  have at_ : f.sections[s.section.val]? = some sec := Array.getElem?_eq_getElem inside
  have number : sec.index = s.section.val := Edited.read_sections holds.2 at_
  have ms : sec ∈ f.sections.toList := by simp [sec]
  obtain ⟨k,facts,frames,trace⟩ := tab.agrees.facts si sec (by rw [si_]; exact at_)
  have empty (none_ : rowOf rows fin s.section.val = ∅) : False := by
    obtain ⟨w,mw,_⟩ := (edges_lead graph1 graph2 made (by rw [tab.agrees.count]; exact inside) (by rw [none_]; simp) t).mp mem
    rw [none_] at mw
    exact mw
  cases frame : k.frames with
  | true => exact (empty (by rw [← si_]; exact tab.frames si sec (by rw [si_]; exact at_) (frames.mp frame))).elim
  | false =>
  have row := ordinary_row made.scanned si (by rw [si_,tab.agrees.count]; exact inside) facts frame
  rw [si_] at row
  split at row
  case isFalse => exact (empty row).elim
  rename_i reads
  obtain ⟨table,rs,loads,decoded,row⟩ := row
  obtain ⟨w,mw,word⟩ := (edges_lead graph1 graph2 made (by rw [tab.agrees.count]; exact inside) (fun w mw high => by
    rw [row] at mw
    obtain ⟨r,_,target⟩ := mw
    exact word_known tab.agrees.sound target high) t).mp mem
  rw [row] at mw
  obtain ⟨r,mr,target⟩ := mw
  have some_ : ScanRows.symbolOf r ≠ 0 := by
    intro zero
    rw [zero,tab.agrees.first] at target
    cases target
  obtain ⟨q,mq,rel,info,used⟩ := (tab.agrees.rows si table rs loads decoded _ some_).mp ⟨r,mr,rfl⟩
  obtain ⟨lead,solid⟩ := tab.leads _ w t target word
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
  have info : q.info = sec.index := by rw [info,si_,number]
  have := Edge.use holds mq rel ms (fixed _ _ _ holds q mq rel sec ms info on) info on plain used some_ row_ (.defined lead solid)
  rwa [number] at this

#print axioms Graphed.uses
#print axioms Graphed.edge

end BaldStage
