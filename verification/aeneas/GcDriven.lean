import ClassStage
import GcCalled
import GcObject
import GcPins
import GcRoots
import GcSwept
import LiveWitness

/-! Stage 82 for a whole link, from what the driver hands to the functions of section GC. `GcDriven` is the list of what the theorems about these functions
leave open. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference Relr.Elf Relr.Elf.Objects
open LinkResolve hiding Demand
open bald_gc_closure (GcGraphView)
open bald_gc_closure.bald_gc_unwind (ArmedFdeGroup)
open bald_gc_closure.bald_gc_pre.markers (Markers)
open bald_gc_start_stop (selection.Wanted)
open GraphEdges ScanSection
open ChaseWaiting (Kept)
open LinkOrderSweep (Has)
variable {σ : Type} [Foreign σ] {τ : Type} [bald_gc_closure.Foreign τ] [bald_gc_closure.Calls τ]
  {υ : Type} [bald_gc_start_stop.Foreign υ] [bald_gc_start_stop.Calls υ]

/-- What section GC works on in one link. -/
structure GcWork (τ υ : Type) [bald_gc_closure.Foreign τ] [bald_gc_start_stop.Foreign υ] where
  /-- The parsed files, and the table of edges. -/
  objs : List (GcFile τ)
  graph : GcGraphView
  /-- The conditional edges: of unwind records, to sections with SHF_LINK_ORDER, and to what markers such as `__start_x` select. -/
  frames : List ArmedFdeGroup
  orders : List ArmedFdeGroup
  marker : Option ArmedFdeGroup
  /-- What kept metadata names. -/
  metadata : GcSection → GcSection → Prop
  /-- The markers, as `defined_markers` lists them and as the search has them, with the sections that refer to them and those that they select. -/
  resolution : bald_gc_start_stop.bald_resolve_types.Resolution (σ := υ)
  names : bald_gc_start_stop.Names
  markers : Markers
  wanted : selection.Wanted bald_gc_start_stop.Names
  referrers : List (GcSection × Nat)
  targets : List (List GcSection)
  /-- The pinned sections, those of them that `Pins::is_root` accepts, and the lookups of the words of the command. -/
  pinned : List GcSection
  kept : GcSection → Prop
  asked : List (List Nat)
  defined : List Nat → Option GcSection
  selected : List Nat → List GcSection
  entry : List GcSection
  /-- The marks at the end, the sections that GC can collect, and the masks of each file before and after the last step of the sweep. -/
  marks : Set GcSection
  collectable : Place → Prop
  before : Nat → List Bool
  after : Nat → List Bool

/-- One file of the link: what the parser notes in it, and what the scan leaves for it. -/
structure GcFileDriven (w : GcWork τ υ) (us : List (Parsed σ)) (b : Binding σ) (file : GcFileId) (old : ByteArray) (f : FileInfo) (obj : GcFile τ) : Prop where
  classed : Classed obj old f
  sound : ScanRows.Sound obj
  /-- A symbol that names a section names one of the file. Symbol 0 names nothing. -/
  inside : ∀ sym n, SymbolEdge.homeOf obj sym = some n → 0 < n ∧ n < obj.sections.val.length
  first : SymbolEdge.target obj 0 = none
  rows : ∀ (si : Aeneas.Std.Usize) table rs, bald_gc_closure.bald_input_types.ObjectFile.relas_for obj si = .ok (.Ok table) → ScanSection.Reads table rs → ∀ sym,
    sym ≠ 0 → ((∃ r ∈ rs, ScanRows.symbolOf r = sym) ↔
      ∃ q ∈ f.sections.toList, q.relocations = true ∧ q.info = si.val ∧ sym ∈ Edited.symbolsOf old q)
  machine : obj.e_machine.val ≠ 40
  /-- It is an object, not the data that `-b binary` asks for. -/
  plain : bald_gc_closure.bald_section_class.features.NameFlags.binary_root obj.name_flags = .ok false
  ordered : ∀ i, (∃ n ∈ obj.link_order_sections.val, n.val = i) ↔ ∃ s, f.sections[i]? = some s ∧ s.flags &&& 0x80 ≠ 0
  asks : obj.may_have_link_order = true ↔ obj.link_order_sections.val ≠ []
  few : obj.link_order_sections.val.length < 2^32
  members : ∀ t ∈ f.sections.toList, t.kind = 17 → ∀ x ∈ groupMembers old t, x < f.sections.size
  /-- A loaded section with SHF_LINK_ORDER describes a loaded one. The reference checks this only for sections with contents. -/
  owners : ∀ s ∈ f.sections.toList, s.flags &&& 2 ≠ 0 → s.flags &&& 0x80 ≠ 0 → s.link ≠ 0 → ∀ o, f.sections[s.link]? = some o → o.flags &&& 2 ≠ 0
  ring : ∀ ring, w.graph.rings.val[file.val]? = some ring → bald_gc_closure.bald_gc_state.group_ring obj = .ok ring
  /-- The scan of the file, its table of targets, and what the search for markers finds in it. -/
  scan : ∃ (goes : Nat → Option GcSection) (rows : List (Set Nat)) (fin : Findings),
    (∃ words c g targets, w.graph.files.val[file.val]? = some g ∧ w.graph.targets.val[file.val]? = some targets ∧ Prepared obj words c g targets goes rows fin) ∧
    GoesTo w.objs us b file.val goes ∧
    /- A zero terminator of .eh_frame has no relocation. -/
    (∀ (si : Aeneas.Std.Usize) s, f.sections[si.val]? = some s →
      (Edited.unwinds old f s = true ∨ ∃ w, Edited.called old f s = some w ∧ (LinkReserved.ascii ".eh_frame.").isPrefixOf w = true) → rowOf rows fin si.val = ∅) ∧
    ∃ (ids : List bald_input_types.GlobalId) (ids' : List bald_gc_closure.bald_input_types.GlobalId), b.files[file.val]? = some ids ∧
      ids.map (fun g => Aeneas.Std.UScalar.val (ty := .U32) g) = ids'.map (fun g => Aeneas.Std.UScalar.val (ty := .U32) g) ∧
      (∀ (a : GcSection) (k : Nat), a.file = file → ((a,k) ∈ w.referrers ↔ a.section.val < f.sections.size ∧
        ∃ e ∈ rowOf rows fin a.section.val, 2^31 ≤ e ∧ MarkerRefs.markOf w.markers obj.first_global.val ids' (e - 2^31) = some k)) ∧
      ∀ t : GcSection, t.file = file → (t ∈ w.pinned ↔ t.section.val ∈ fin.pins)
  masked : Masked obj f (fun n => b.dropped n.1 n.2 = true) w.collectable (fun n => ∃ s ∈ w.marks, spot s = n) file.val (w.before file.val) (w.after file.val)

/-- Section `s` is metadata that is neither loaded nor debug information, and one of its relocations names a symbol in section `t`. -/
inductive GcNamedBy (w : GcWork τ υ) (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ) (s t : GcSection) : Prop
  | uses {old f obj sec si table rs r goes e} : Holds raw s.file.val old f → w.objs[s.file.val]? = some obj → f.sections[s.section.val]? = some sec →
      Edited.lasting sec = true → Edited.followed old f sec = true → Edited.unwinds old f sec = false → Aeneas.Std.UScalar.val (ty := .Usize) si = s.section.val →
      bald_gc_closure.bald_input_types.ObjectFile.relas_for obj si = .ok (.Ok table) → ScanSection.Reads table rs → r ∈ rs →
      GoesTo w.objs us b s.file.val goes → SymbolEdge.target obj (ScanRows.symbolOf r) = some e → Word s.file goes e t → GcNamedBy w raw us b s t

/-- What the driver does for a link with section GC. `words` are those of the command. -/
structure GcDriven (w : GcWork τ υ) (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ) (words : List (List Nat)) (live : Nat → Nat → Bool) : Prop where
  twins : Twins us w.objs
  indexed : ∃ look, ∀ (file : Nat) u old f, us[file]? = some u → Holds raw file old f → Indexed look u old f
  count : w.graph.files.val.length = raw.length ∧ w.graph.rings.val.length = raw.length
  few : raw.length < 2^32 ∧ ∀ p ∈ us, p.file.sections.val.length < 2^31
  /-- No file has more global numbers than symbols. -/
  short : Short us b
  files : ∀ (file : GcFileId) old f obj, Holds raw file.val old f → w.objs[file.val]? = some obj → GcFileDriven w us b file old f obj
  /-- The groups of conditional edges. Unwind records name only their functions. -/
  silent : ∀ G ∈ w.frames, ∀ a t, ¬UnwindPass.Keeps G a t
  orders : ∀ G, G ∈ w.orders ↔ ∃ (fi : Aeneas.Std.Usize) (obj : GcFile τ), w.objs[fi.val]? = some obj ∧
    bald_gc_closure.bald_gc_unwind.link_order_group fi obj = .ok (some G)
  marker : ∀ a t, (∃ G ∈ w.marker, UnwindPass.Keeps G a t) ↔ ∃ k T, (a,k) ∈ w.referrers ∧ w.targets[k]? = some T ∧ t ∈ T
  metadata : ∀ s t, w.metadata s t → GcNamedBy w raw us b s t
  /-- The markers. -/
  started : Started w.resolution w.names w.markers raw us b
  asks : w.wanted.number = bald_gc_start_stop.Names.Insts.Bald_gc_start_stopSelectionWanted.number
  /-- Without a marker nothing has to be selected. -/
  selected : spelled w.names ≠ [] → Answers w.wanted w.names (spelled w.names) → Selected w.wanted w.names (spelled w.names) raw w.targets υ
  refer : ∀ (a : GcSection) (k : Nat), (a,k) ∈ w.referrers → a.file.val < raw.length
  picked : ∀ T ∈ w.targets, ∀ t ∈ T, ∃ old f, Holds raw t.file.val old f ∧ t.section.val < f.sections.size
  /-- No section that a marker selects has SHF_EXCLUDE. -/
  plain : ∀ file old f s x, Holds raw file old f → s ∈ f.sections.toList → s.flags &&& 2 ≠ 0 → x ∈ spelled w.names → Edited.called old f s = some x →
    s.flags &&& 0x80000000 = 0
  /-- The roots, and the marking from them. -/
  pinned : ∀ t ∈ w.pinned, t.file.val < raw.length
  /-- `Pins::is_root` asks this of the section's name and header. -/
  roots : ∀ t ∈ w.pinned, ∀ old f s called word header, Holds raw t.file.val old f → s ∈ f.sections.toList → s.index = t.section.val →
    Edited.called old f s = some called → Tests word header s called → ∃ alloc,
      (w.kept t ↔ b.dropped (spot t).1 (spot t).2 ≠ true ∧ bald_section_class.pin_is_root word header alloc false false false = .ok true)
  worded : Worded raw us b words w.defined w.selected
  all : ∀ x ∈ words, x ∈ w.asked
  only_ : ∀ x ∈ w.asked, x ∈ words ++ ["_init","_fini"].map LinkReserved.ascii
  entry : ∀ s ∈ w.entry, s ∈ rootsOf w.defined w.selected w.asked
  marks : w.marks = LateMarks.Least (fun s t => Kept (w.frames ++ w.orders ++ w.marker.toList) s t ∨ t ∈ GcExpand.leads w.graph s)
    (fun m => {t | ∃ s ∈ m, w.metadata s t}) ({s | s ∈ ([] : List GcSection)} ∪ {s | s ∈ w.pinned ∧ w.kept s} ∪ {s | s ∈ w.entry} ∪
      {s | s ∈ rootsOf w.defined w.selected w.asked})
  /-- The sweep. -/
  collects : ∀ n old f s called, Shows raw n old f s called → Edited.unwinds old f s = false → ¬Equivalence.Traced called → w.collectable n
  live : ∀ file n, live file n = true ↔ ¬(Real us (file,n) ∧ Has (w.after file) n)

variable {x : Settings} {d : Demand} {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ} {opt : LinkOptions}
  {i : Input} {ps : List Part} {w : GcWork τ υ} {words : List (List Nat)} {live : Nat → Nat → Bool}

private theorem fileWith {k : Nat} (small : k < 2^32) : ∃ x : GcFileId, x.val = k := ⟨⟨BitVec.ofNat 32 k⟩,Nat.mod_eq_of_lt small⟩

/-- All that is known about file number `file`. -/
private theorem GcDriven.at (h : GcDriven w raw us b words live) (l : Linking x d raw us m b opt i ps) {file : GcFileId} (here : file.val < raw.length) :
    ∃ old f u obj, Holds raw file.val old f ∧ us[file.val]? = some u ∧ Reads u old f ∧ w.objs[file.val]? = some obj ∧ Twin u.file obj ∧
      GcFileDriven w us b file old f obj := by
  have parsed : us[file.val]? = some (us[file.val]'(by rw [l.reads.length_eq]; exact here)) := List.getElem?_eq_getElem _
  obtain ⟨old,f,holds,reads⟩ := l.reads_of parsed
  obtain ⟨obj,at_,twin⟩ := h.twins.at parsed
  exact ⟨old,f,_,obj,holds,parsed,reads,at_,twin,h.files file old f obj holds at_⟩

private theorem GcDriven.listed (h : GcDriven w raw us b words live) (l : Linking x d raw us m b opt i ps) {file : GcFileId} {old : ByteArray} {f : FileInfo}
    {u : Parsed σ} {obj : GcFile τ} (holds : Holds raw file.val old f) (parsed : us[file.val]? = some u) (reads : Reads u old f) (twin : Twin u.file obj)
    (q : GcFileDriven w us b file old f obj) : Listed obj old f := by
  obtain ⟨look,indexed⟩ := h.indexed
  refine twin.listed rfl reads.toReadsTables (indexed _ _ _ _ parsed holds) q.machine q.ordered q.asks ?_ q.few
  intro s ms order
  by_cases zero : s.link = 0
  · have := (numbered holds.2 ms).1; omega
  · obtain ⟨o,at_,_⟩ := Edited.steady_ordered (steady_of l holds) ms order zero
    exact (Array.getElem?_eq_some_iff.mp at_).choose

omit [bald_gc_start_stop.Calls υ] in
private theorem GcDriven.tidy (l : Linking x d raw us m b opt i ps) {file : GcFileId} {old : ByteArray} {f : FileInfo} {obj : GcFile τ}
    (holds : Holds raw file.val old f) (q : GcFileDriven w us b file old f obj) : Tidy old f := by
  obtain ⟨_,_,members,made⟩ := l.decoded.read
  exact ⟨(l.tidy members made holds).1,q.members⟩

/-- Where a symbol leads according to section GC, there is a section with contents, and stage 81 says the same. -/
private theorem GcDriven.leads (h : GcDriven w raw us b words live) (l : Linking x d raw us m b opt i ps) {file : GcFileId} {old : ByteArray} {f : FileInfo}
    {obj : GcFile τ} (here : w.objs[file.val]? = some obj) (q : GcFileDriven w us b file old f obj) {goes : Nat → Option GcSection}
    (bound : GoesTo w.objs us b file.val goes) {sym e : Nat} {t : GcSection} (way : SymbolEdge.target obj sym = some e) (word : Word file goes e t) :
    Leads us b file.val sym (spot t) ∧ Solid raw (spot t) := by
  -- The section is one of the file that defines the symbol.
  have real : Real us (spot t) ∧ t.section.val ≠ 0 := by
    have within {file' : GcFileId} {obj' : GcFile τ} {sym' : Nat} (there : w.objs[file'.val]? = some obj') (same : t.file.val = file'.val)
        (home : SymbolEdge.homeOf obj' sym' = some t.section.val) : Real us (spot t) ∧ t.section.val ≠ 0 := by
      have len := h.twins.length_eq
      have low : file'.val < raw.length := by
        have := (List.getElem?_eq_some_iff.mp there).choose
        rw [← l.reads.length_eq]; omega
      obtain ⟨old',f',u',obj'',_,parsed',_,at_,twin',q'⟩ := h.at l low
      obtain rfl := Option.some.inj (there.symm.trans at_)
      obtain ⟨some_,inside⟩ := q'.inside _ _ home
      exact ⟨⟨u',by rw [spot,same]; exact parsed',by rw [spot,twin'.sections.length_eq]; exact inside⟩,by omega⟩
    unfold SymbolEdge.target at way
    split at way
    · cases way
    split at way
    · obtain rfl := Option.some.inj way
      unfold Word at word
      rw [ite_eq_left (by omega),Nat.add_sub_cancel_left] at word
      obtain ⟨g,s,obj',_,_,there,file_,home⟩ := (bound sym t).mp word
      have low := (List.getElem?_eq_some_iff.mp there).choose
      obtain ⟨file',eq⟩ : ∃ x : GcFileId, x.val = s.file.val := ⟨t.file,file_⟩
      exact within (file' := file') (by rw [eq]; exact there) (file_.trans eq.symm) home
    · unfold Word at word
      rw [ite_eq_right (Nat.not_le_of_lt (q.sound.sections sym e way))] at word
      obtain ⟨rfl,rfl⟩ := word
      exact within here rfl way
  have leads := h.twins.leads (fun p mp => by
    obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp mp
    obtain ⟨old,f,_,reads⟩ := l.reads_of at_
    exact ⟨old,f,reads.toReadsTables⟩) bound here q.sound real.2 way word
  exact ⟨leads,l.solid leads real.1 real.2⟩

private theorem GcDriven.tabled (h : GcDriven w raw us b words live) (l : Linking x d raw us m b opt i ps) {file : GcFileId} {old : ByteArray} {f : FileInfo}
    {u : Parsed σ} {obj : GcFile τ} (holds : Holds raw file.val old f) (parsed : us[file.val]? = some u) (reads : Reads u old f)
    (here : w.objs[file.val]? = some obj) (twin : Twin u.file obj) (q : GcFileDriven w us b file old f obj) {goes : Nat → Option GcSection} {rows : List (Set Nat)}
    {fin : Findings}
    (prepared : ∃ words c g targets, w.graph.files.val[file.val]? = some g ∧ w.graph.targets.val[file.val]? = some targets ∧ Prepared obj words c g targets goes rows fin)
    (bound : GoesTo w.objs us b file.val goes)
    (frames : ∀ (si : Aeneas.Std.Usize) s, f.sections[si.val]? = some s →
      (Edited.unwinds old f s = true ∨ ∃ w, Edited.called old f s = some w ∧ (LinkReserved.ascii ".eh_frame.").isPrefixOf w = true) → rowOf rows fin si.val = ∅) :
    Tabled1 raw us b w.graph file old f obj goes rows fin := by
  have listed := h.listed l holds parsed reads twin q
  have symbols : obj.symbols.val.length = f.symbols.size := by
    have := congrArg List.length twin.symbols
    simp only [List.length_map] at this
    rw [← this,reads.symbols.1]
  obtain ⟨_,_,members,made⟩ := l.decoded.read
  have loaded := (l.tidy members made holds).2.2
  refine ⟨prepared,⟨by simpa using listed.headers.length_eq,symbols,q.sound,q.first,q.rows,q.classed.facts loaded,q.classed.readable⟩,?_,?_,frames⟩
  · exact fun sym e t way word => h.leads l here q bound way word
  · intro sym n leads real some_
    refine h.twins.found bound (by rw [l.reads.length_eq]; exact h.few.1) here h.few.2 ?_ leads real some_
    -- A symbol that leads somewhere is one of the file.
    have low : sym < u.file.symbols.val.length := by
      cases leads with
      | own parsed' _ row _ _ =>
        obtain rfl := Option.some.inj (parsed.symm.trans parsed')
        exact (List.getElem?_eq_some_iff.mp row).choose
      | global bound_ _ _ _ _ _ =>
        obtain ⟨u',parsed',low⟩ := h.short _ _ _ bound_
        obtain rfl := Option.some.inj (parsed.symm.trans parsed')
        exact low
    rw [symbols,← reads.symbols.1]; exact low

/-- The scan lists the sections that `is_pinned` accepts, as `Pinned` wants it. -/
private theorem GcDriven.pins (h : GcDriven w raw us b words live) (l : Linking x d raw us m b opt i ps) :
    Pinned raw (fun n => b.dropped n.1 n.2 = true) w.pinned w.kept := by
  obtain ⟨_,_,members,made⟩ := l.decoded.read
  -- The pins that the scan of a file leaves.
  have scan {file : GcFileId} {old : ByteArray} {f : FileInfo} {obj : GcFile τ} (holds : Holds raw file.val old f) (q : GcFileDriven w us b file old f obj)
      (count : obj.sections.val.length = f.sections.size) {t : GcSection} (same : t.file = file) :
      t ∈ w.pinned ↔ ∃ si : Aeneas.Std.Usize, si.val = t.section.val ∧ si.val < f.sections.size ∧ PinnedAt obj si := by
    obtain ⟨goes,rows,fin,⟨_,_,_,_,_,_,prepared⟩,_,frames,_,_,_,_,_,pins⟩ := q.scan
    rw [pins t same,scanned_pins q.plain prepared.scanned ?_]
    · simp [ChunkTables.none_,count]
    · intro si k _ high facts frame
      have inside : si.val < f.sections.size := by rw [← count]; exact high
      have at_ : f.sections[si.val]? = some (f.sections[si.val]'inside) := Array.getElem?_eq_getElem inside
      have empty : rowOf rows fin si.val = ∅ := by
        by_cases on : Edited.scanned (f.sections[si.val]'inside) = true
        · obtain ⟨k',facts',framed,_⟩ := q.classed.facts (l.tidy members made holds).2.2 si _ at_ on
          have eq := facts.symm.trans facts'
          simp only [Aeneas.Std.Result.ok.injEq,Prod.mk.injEq] at eq
          exact frames si _ at_ (framed.mp (eq.2.1 ▸ frame))
        · exact unread_row prepared.scanned si high fun yes => on ((q.classed.readable _ _ at_).mp yes)
      have long := scanned_length prepared.scanned (Nat.zero_le _)
      unfold rowOf at empty
      obtain ⟨row,is⟩ : ∃ row, (rows ++ [fin.edges])[si.val+1]? = some row := ⟨_,List.getElem?_eq_getElem (by simp at long ⊢; omega)⟩
      rw [is,Option.getD_some] at empty
      simpa [empty] using is
  have get {file : Nat} {old : ByteArray} {f : FileInfo} (holds : Holds raw file old f) : ∃ (fi : GcFileId) (obj : GcFile τ), fi.val = file ∧
      GcFileDriven w us b fi old f obj ∧ obj.sections.val.length = f.sections.size := by
    have here := (List.getElem?_eq_some_iff.mp holds.1).choose
    have few := h.few.1
    obtain ⟨fi,rfl⟩ := fileWith (k := file) (by omega)
    obtain ⟨old',f',u,obj,holds',parsed,reads,_,twin,q⟩ := h.at l here
    obtain ⟨rfl,rfl⟩ := holds.same holds'
    exact ⟨fi,obj,rfl,q,by simpa using (h.listed l holds parsed reads twin q).headers.length_eq⟩
  have wide {k : Nat} (small : k < 2^32) : ∃ si : Aeneas.Std.Usize, si.val = k := ⟨Aeneas.Std.UScalar.cast .Usize (⟨BitVec.ofNat 32 k⟩ : Aeneas.Std.U32),by
    rw [Aeneas.Std.U32.cast_Usize_val_eq]; exact Nat.mod_eq_of_lt small⟩
  -- A listed section, with what the bytes say about it.
  have known {t : GcSection} (mem : t ∈ w.pinned) : ∃ old f s n header, Holds raw t.file.val old f ∧ s ∈ f.sections.toList ∧ s.index = t.section.val ∧
      Edited.lasting s = true ∧ Edited.called old f s = some (n.val.map Aeneas.Std.UScalar.val) ∧ Tests n header s (n.val.map Aeneas.Std.UScalar.val) ∧
        bald_section_class.is_pinned n header = .ok true := by
    obtain ⟨old,f,_,obj,holds,_,_,_,_,q⟩ := h.at l (h.pinned t mem)
    obtain ⟨fi,obj',same,q',count⟩ := get holds
    obtain rfl : fi = t.file := Aeneas.Std.UScalar.eq_of_val_eq same
    obtain ⟨si,is,inside,pin⟩ := (scan holds q' count rfl).mp mem
    have at_ : f.sections[si.val]? = some (f.sections[si.val]'inside) := Array.getElem?_eq_getElem inside
    have ms : f.sections[si.val]'inside ∈ f.sections.toList := by simp
    have on := (q'.classed.readable _ _ at_).mp pin.1
    obtain ⟨header,n,tests,named,_,iff_⟩ := q'.classed.pinned at_ on
    exact ⟨old,f,_,n,_,holds,ms,(Edited.read_sections holds.2 at_).trans is,Edited.steady_scanned (steady_of l holds) ms on,named,tests,iff_.mp pin⟩
  refine ⟨?_,?_,?_⟩
  · intro n old f s called shows
    obtain ⟨fi,obj,eq,q,count⟩ := get shows.holds
    have low := numbered shows.holds.2 shows.here
    rw [shows.index] at low
    obtain ⟨si,is⟩ := wide (k := n.2) (by omega)
    have at_ : f.sections[si.val]? = some s := by rw [is]; exact low.2.1
    have on : Edited.scanned s = true := by
      have both : s.flags &&& 0x200082 &&& 2 = s.flags &&& 2 := by rw [Nat.and_assoc]; rfl
      have : s.flags &&& 0x200082 ≠ 0 := fun zero => shows.loaded (by rw [← both,zero]; rfl)
      simp [Edited.scanned,this]
    obtain ⟨header,word,tests,named,_,iff_⟩ := q.classed.pinned at_ on
    obtain rfl := Option.some.inj (shows.named.symm.trans named)
    refine ⟨word,_,tests,fun pin => ?_⟩
    obtain ⟨sec,sec_⟩ : ∃ x : bald_gc_closure.bald_input_types.SectionId, x.val = n.2 := ⟨⟨BitVec.ofNat 32 n.2⟩,Nat.mod_eq_of_lt (by omega)⟩
    refine ⟨⟨fi,sec⟩,(scan (by rw [eq]; exact shows.holds) q count rfl).mpr ⟨si,by rw [is]; exact sec_.symm,by rw [is]; exact low.1,iff_.mpr pin⟩,?_⟩
    exact Prod.ext eq sec_
  · intro t mem old f s called holds ms index named
    obtain ⟨old',f',s',n,header,holds',ms',index',_,named',tests,pin⟩ := known mem
    obtain ⟨rfl,rfl⟩ := holds.same holds'
    obtain rfl := Edited.read_single holds.2 ms ms' (index.trans index'.symm)
    obtain rfl := Option.some.inj (named.symm.trans named')
    obtain ⟨alloc,is⟩ := h.roots t mem old f s _ n header holds ms index named tests
    exact ⟨n,header,alloc,tests,pin,is⟩
  · intro t mem
    obtain ⟨old,f,s,n,_,holds,ms,index,lasts,named,_⟩ := known mem
    exact ⟨old,f,s,_,holds,ms,index,lasts,named⟩

/-- **The tables of a link are as `Marking` says**, if the driver does what `GcDriven` lists. -/
theorem GcDriven.marking (h : GcDriven w raw us b words live) (l : Linking x d raw us m b opt i ps) :
    ∃ roots edges, Marking raw us b words roots edges w.collectable live := by
  have fixed := l.fixed
  have few := h.few.1
  -- What the theorems about one file give for a file of the bytes.
  have get {file : Nat} {old : ByteArray} {f : FileInfo} (holds : Holds raw file old f) : ∃ (fi : GcFileId) (u : Parsed σ) (obj : GcFile τ), fi.val = file ∧
      us[fi.val]? = some u ∧ Reads u old f ∧ w.objs[fi.val]? = some obj ∧ Twin u.file obj ∧ GcFileDriven w us b fi old f obj := by
    have here := (List.getElem?_eq_some_iff.mp holds.1).choose
    obtain ⟨fi,rfl⟩ := fileWith (k := file) (by omega)
    obtain ⟨old',f',u,obj,holds',parsed,reads,at_,twin,q⟩ := h.at l here
    obtain ⟨rfl,rfl⟩ := holds.same holds'
    exact ⟨fi,u,obj,rfl,parsed,reads,at_,twin,q⟩
  have lists {fi : GcFileId} {obj : GcFile τ} (at_ : w.objs[fi.val]? = some obj) : ∃ old f, Holds raw fi.val old f ∧ Listed obj old f ∧ Tidy old f ∧
      GcFileDriven w us b fi old f obj := by
    have here : fi.val < raw.length := by
      have := (List.getElem?_eq_some_iff.mp at_).choose
      rw [← l.reads.length_eq,h.twins.length_eq]; exact this
    obtain ⟨old,f,u,obj',holds,parsed,reads,at',twin,q⟩ := h.at l here
    obtain rfl := Option.some.inj (at_.symm.trans at')
    exact ⟨old,f,holds,h.listed l holds parsed reads twin q,GcDriven.tidy l holds q,q⟩
  have ringed : Ringed τ raw w.graph := by
    intro file ring at_
    have here : file.val < raw.length := by rw [← h.count.2]; exact (List.getElem?_eq_some_iff.mp at_).choose
    obtain ⟨old,f,u,obj,holds,parsed,reads,_,twin,q⟩ := h.at l here
    exact ⟨old,f,holds,obj,h.listed l holds parsed reads twin q,GcDriven.tidy l holds q,q.ring ring at_⟩
  have graphed : Graphed τ raw us b w.graph := by
    refine ⟨fun file inside => ?_,h.count.1,few,fun file old f t holds mt kind x mx y my => ringed.rings h.count.2 few holds mt kind mx my,
      fun s t next => ringed.sibling next⟩
    obtain ⟨old,f,u,obj,holds,parsed,reads,at_,twin,q⟩ := h.at l (by rw [← h.count.1]; exact inside)
    obtain ⟨goes,rows,fin,prepared,bound,frames,_⟩ := q.scan
    exact ⟨old,f,holds,obj,goes,rows,fin,h.tabled l holds parsed reads at_ twin q prepared bound frames⟩
  have scanned {s : Objects.Section} {bit : Nat} (within : 0x200082 &&& bit = bit) (on : s.flags &&& bit ≠ 0) : Edited.scanned s = true := by
    have both : s.flags &&& 0x200082 &&& bit = s.flags &&& bit := by rw [Nat.and_assoc,within]
    have : s.flags &&& 0x200082 ≠ 0 := fun zero => on (by rw [← both,zero]; simp)
    simp [Edited.scanned,this]
  have solid (file : Nat) (old : ByteArray) (f : FileInfo) (s : Objects.Section) (holds : Holds raw file old f) (ms : s ∈ f.sections.toList)
      (order : s.flags &&& 0x80 ≠ 0) (some_ : s.link ≠ 0) : Edited.lasting s = true ∧ Solid raw (file,s.link) := by
    have steady := steady_of l holds
    obtain ⟨o,at_,lasts⟩ := Edited.steady_ordered steady ms order some_
    exact ⟨Edited.steady_scanned steady ms (scanned (by decide) order),old,f,o,holds,
      by rw [← Array.getElem?_toList] at at_; exact List.mem_of_getElem? at_,Edited.read_sections holds.2 at_,lasts⟩
  have orders : Orders τ raw w.orders := by
    refine ⟨fun G mem => ?_,fun fi old f holds => ?_⟩
    · obtain ⟨fi,obj,at_,ran⟩ := (h.orders G).mp mem
      have low : fi.val < raw.length := by
        have := (List.getElem?_eq_some_iff.mp at_).choose
        rw [← l.reads.length_eq,h.twins.length_eq]; exact this
      obtain ⟨fi',eq⟩ := fileWith (k := fi.val) (by omega)
      obtain ⟨old,f,holds,listed,_⟩ := lists (fi := fi') (by rw [eq]; exact at_)
      exact ⟨fi,old,f,obj,by rw [← eq]; exact holds,listed,ran⟩
    · obtain ⟨fi',u,obj,eq,parsed,reads,at_,twin,q⟩ := get holds
      exact ⟨obj,h.listed l (by rw [eq]; exact holds) parsed reads twin q,fun G ran => (h.orders G).mpr ⟨fi,obj,by rw [← eq]; exact at_,ran⟩⟩
  -- The markers.
  have chosen {k : Nat} {x : List Nat} (name_ : (spelled w.names)[k]? = some x) :=
    h.selected (fun none_ => by rw [none_] at name_; cases name_) (numbered_answers h.started.numbered h.asks)
  have picked (k : Nat) (x : List Nat) (T : List GcSection) (name_ : (spelled w.names)[k]? = some x) (at_ : w.targets[k]? = some T) (t : GcSection)
      (mem : t ∈ T) : ∃ old f s, Shows raw (spot t) old f s x ∧ Edited.lasting s = true := by
    refine (chosen name_).picked ?_ ?_ h.picked name_ at_ mem
    · exact fun file old f s x holds ms on mx named => ⟨h.plain file old f s x holds ms on mx named,
        Edited.steady_scanned (steady_of l holds) ms (scanned (by decide) on)⟩
    · intro file old f s holds ms
      obtain ⟨_,_,_,_,_,_,_,_,q⟩ := get holds
      obtain ⟨_,_,_,_,_,_,named,_⟩ := q.classed.rows s.index s (numbered holds.2 ms).2.1
      exact ⟨_,named⟩
  have referrers : Referrers τ raw us b w.graph (spelled w.names) w.referrers := by
    refine ⟨fun file inside => ?_,fun a k mem => by rw [h.count.1]; exact h.refer a k mem,h.count.1,few⟩
    obtain ⟨old,f,u,obj,holds,parsed,reads,at_,twin,q⟩ := h.at l (by rw [← h.count.1]; exact inside)
    obtain ⟨goes,rows,fin,prepared,bound,frames,ids,ids',has,alike,finds,_⟩ := q.scan
    refine ⟨old,f,holds,obj,goes,rows,fin,_,h.tabled l holds parsed reads at_ twin q prepared bound frames,
      h.started.called holds parsed twin.first ?_ has alike,finds⟩
    intro sym y row
    have low := (Array.getElem?_eq_some_iff.mp row).choose
    have := reads.globals (l.sorted holds low) sym y row
    rw [twin.first] at this
    omega
  have refers := referrers.referred fixed (targets := w.targets)
    (fun k x name_ => by
      obtain ⟨T,at_,all⟩ := (chosen name_).picks name_
      exact ⟨T,at_,fun n old f s shows _ => all n old f s shows⟩) picked
  have metadata (s t : GcSection) (named : w.metadata s t) : Edge raw us b (spot s) (spot t) := by
    obtain @⟨old,f,obj,sec,si,table,rs,r,goes,e,holds,at_,there,lasts,followed,plain,si_,loads,decoded,mr,bound,way,word⟩ := h.metadata s t named
    have q := h.files s.file old f obj holds at_
    obtain ⟨old',f',holds',listed,_⟩ := lists at_
    obtain ⟨rfl,rfl⟩ := holds.same holds'
    have some_ : ScanRows.symbolOf r ≠ 0 := fun zero => by rw [zero,q.first] at way; cases way
    obtain ⟨p,mp,rel,info,used⟩ := (q.rows si table rs loads decoded _ some_).mp ⟨r,mr,rfl⟩
    obtain ⟨leads,solid⟩ := h.leads l at_ q bound way word
    have index := Edited.read_sections holds.2 there
    obtain ⟨y,row⟩ : ∃ y, f.symbols[ScanRows.symbolOf r]? = some y := by
      refine ⟨_,Array.getElem?_eq_getElem ?_⟩
      obtain ⟨old',f',u,obj',holds',_,reads,at',twin,_⟩ := h.at l (List.getElem?_eq_some_iff.mp holds.1).choose
      obtain ⟨rfl,rfl⟩ := holds.same holds'
      obtain rfl := Option.some.inj (at_.symm.trans at')
      have symbols := congrArg List.length twin.symbols
      simp only [List.length_map,reads.symbols.1] at symbols
      rw [symbols]
      by_contra far
      unfold SymbolEdge.target at way
      rw [ite_eq_left (Nat.le_of_not_lt far)] at way
      cases way
    have := Edge.use holds mp rel (by rw [← Array.getElem?_toList] at there; exact List.mem_of_getElem? there) lasts
      (by rw [info,si_,index]) followed plain used some_ row (.defined leads solid)
    rwa [index] at this
  have waits := waits_exact few orders solid h.silent metadata refers h.marker
  refine graphed.rooted fixed waits h.marks rfl h.entry (h.pins l) h.worded h.all h.only_ rfl ?_ h.collects
  -- The sweep.
  refine ⟨?_,fun n none_ => (h.live n.1 n.2).mpr fun both => none_ both.1⟩
  rintro n ⟨old,f,s,called,shows,_⟩
  obtain ⟨fi,u,obj,eq,parsed,reads,at_,twin,q⟩ := get shows.holds
  have holds : Holds raw fi.val old f := by rw [eq]; exact shows.holds
  have low := numbered holds.2 shows.here
  rw [shows.index] at low
  have dead := q.masked.dead (h.listed l holds parsed reads twin q) holds (fun s ms on order some_ => by
    obtain ⟨o,at_,lasts⟩ := Edited.steady_ordered (steady_of l holds) ms order some_
    exact ⟨o,at_,q.owners s ms on order some_ o at_,lasts⟩) (n := n.2) ⟨s,low.2.1,shows.loaded⟩
  have real : Real us (fi.val,n.2) := ⟨u,parsed,by
    have : u.file.sections.val.length = f.sections.size := by simpa using reads.sections.length_eq
    rw [this]; exact low.1⟩
  have same : (fi.val,n.2) = n := by rw [eq]
  rw [h.live,← eq,dead]
  rw [same] at real ⊢
  exact ⟨fun k d => k ⟨real,d⟩,fun k d => k d.2⟩

/-- What is left to prove about the driver, for the links of `Marks`. Without section GC only the losers of the groups go. -/
def GcDrives (τ υ : Type) [bald_gc_closure.Foreign τ] [bald_gc_closure.Calls τ] [bald_gc_start_stop.Foreign υ] [bald_gc_start_stop.Calls υ] (s : Stages σ) : Prop :=
  ∀ files args d x xs raw m us b live, Equivalence.Asks files args d → Readable d → Read s files args x raw us → s.bind x us = some b →
    Arguments files args x xs → Extracted d x raw m → SameReading us raw → x.finish.wrap = [] →
    (∀ opt i ps, Offers d b.Own opt → Decoded d opt i ps → SameFiles x d raw m i ∧ Bound d raw us m b opt i ps) → s.live x us b = some live →
      if d.request.gc then ∃ w : GcWork τ υ, GcDriven w raw us b (Spared.words d.request.options) live
      else ∀ n, live n.1 n.2 = true ↔ ¬(Real us n ∧ b.dropped n.1 n.2 = true)

theorem GcDrives.marks {s : Stages σ} (h : GcDrives τ υ s) : Marks s := by
  intro files args d x xs raw m us b live asks readable read bind args_ extracted reading unwrapped bound ran
  have made := h files args d x xs raw m us b live asks readable read bind args_ extracted reading unwrapped bound ran
  obtain ⟨i,ps,decoded⟩ := readable
  obtain ⟨same,names⟩ := bound _ _ _ .plain decoded
  have l : Linking x d raw us m b d.request.options i ps := ⟨same,reading,by rw [unwrapped]; rfl,decoded,names⟩
  cases gc : d.request.gc with
  | true =>
    simp only [gc,ite_true] at made ⊢
    obtain ⟨w,driven⟩ := made
    obtain ⟨roots,edges,tables⟩ := driven.marking l
    exact ⟨roots,edges,_,tables⟩
  | false =>
    simp only [gc,Bool.false_eq_true,ite_false] at made ⊢
    refine ⟨?_,fun n none_ => (made n).mpr fun both => none_ both.1⟩
    rintro n ⟨old,f,s,called,shows,_⟩
    rw [made]
    exact ⟨fun k d => k ⟨shows.real l,d⟩,fun k d => k d.2⟩

/-- **Stage 82, if the driver does what `GcDrives` says**, for the links that `Aside` does not leave out. -/
theorem GcDrives.sound {s : Stages σ} (h : GcDrives τ υ s) {files args d x xs raw m us b live} (asks : Equivalence.Asks files args d) (readable : Readable d)
    (read : Read s files args x raw us) (bind : s.bind x us = some b) (arguments : Arguments files args x xs) (extracted : Extracted d x raw m)
    (reading : SameReading us raw) (bound : ∀ opt i ps, Offers d b.Own opt → Decoded d opt i ps → SameFiles x d raw m i ∧ Bound d raw us m b opt i ps)
    (ran : s.live x us b = some live) (aside : Aside files args d x raw us m b) :
    ∀ opt i ps, Offers d b.Own opt → Decoded d opt i ps → Live d us opt m live i ps :=
  live_sound h.marks files args d x xs raw m us b live asks readable read bind arguments extracted reading bound ran aside

#print axioms GcDriven.marking
#print axioms GcDrives.marks
#print axioms GcDrives.sound
end BaldStage
