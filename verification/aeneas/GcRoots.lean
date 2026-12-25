import GcStage
import SectionPins

/-! Stage 82: the pinned sections among the roots are those that `Marking` asks for, and GNU ld keeps each of them. -/
namespace BaldStage
open LinkObjects LinkReference Relr.Elf Relr.Elf.Objects
open bald_section_class (is_pinned pin_is_root)

/-- The section header and the name that Bald tests are those of this section. -/
structure Tests (word : Aeneas.Std.Slice Aeneas.Std.U8) (header : bald_section_class.bald_elf_abi.Shdr) (s : Objects.Section) (called : List Nat) : Prop where
  word : SectionPins.bytes word = called
  kind : header.sh_type.val = s.kind
  flags : header.sh_flags.val = s.flags

/-- The sections that the scan notes as pinned, and the answers of `Pins::is_root` for a program. -/
structure Pinned (raw : List ByteArray) (dropped : Place → Prop) (listed : List GcSection) (kept : GcSection → Prop) : Prop where
  noted : ∀ n old f s called, Shows raw n old f s called → ∃ word header, Tests word header s called ∧
    (is_pinned word header = .ok true → ∃ t ∈ listed, spot t = n)
  answer : ∀ t ∈ listed, ∀ old f s called, Holds raw t.file.val old f → s ∈ f.sections.toList → s.index = t.section.val → Edited.called old f s = some called →
    ∃ word header alloc, Tests word header s called ∧ is_pinned word header = .ok true ∧
      (kept t ↔ ¬dropped (spot t) ∧ pin_is_root word header alloc false false false = .ok true)
  /-- Each has a name that the reference reads. -/
  named : ∀ t ∈ listed, ∃ old f s called, Holds raw t.file.val old f ∧ s ∈ f.sections.toList ∧ s.index = t.section.val ∧
    Edited.lasting s = true ∧ Edited.called old f s = some called

variable {raw : List ByteArray} {dropped : Place → Prop} {listed : List GcSection} {kept : GcSection → Prop}

/-- `pinned` in `Graphed.marking`. -/
theorem Pinned.first (h : Pinned raw dropped listed kept) {n : Place} {old : ByteArray} {f : FileInfo} {s : Objects.Section} {called : List Nat}
    (shows : Shows raw n old f s called) (safe : ¬dropped n)
    (why : s.flags &&& 0x200000 ≠ 0 ∨ s.kind = 7 ∧ s.flags = 2 ∨ (LinkArrays.family called).isSome ∨ startup called s.flags = true) :
    ∃ t ∈ listed, kept t ∧ spot t = n := by
  have test : SectionPins.pinned called s.kind s.flags = true := by
    unfold SectionPins.pinned
    have stays := shows.stays
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,ne_eq]
    refine ⟨stays,?_⟩
    rcases why with keep | ⟨note,flags⟩ | array | start
    · exact .inl (.inl (.inl keep))
    · exact .inl (.inr ⟨note,by rw [flags]; rfl⟩)
    · exact .inr (SectionPins.covers_name _ (.inl array))
    · refine .inr (SectionPins.covers_name _ (.inr ?_))
      simp only [startup,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at start
      exact start.1
  obtain ⟨word,header,same,find⟩ := h.noted n old f s called shows
  obtain ⟨t,mem,rfl⟩ := find (SectionPins.noted word header (by rw [same.word,same.kind,same.flags]; exact test))
  obtain ⟨word,header,alloc,same,candidate,asks⟩ := h.answer t mem old f s called shows.holds shows.here shows.index shows.named
  refine ⟨t,mem,asks.mpr ⟨safe,?_⟩,rfl⟩
  rw [SectionPins.root_exact word header alloc candidate,same.word,same.kind,same.flags,test]

variable {σ : Type} [bald_output_apply_types.Foreign σ] {us : List (Parsed σ)} {b : Binding σ} {words : List (List Nat)}

/-- `origin` in `Graphed.marking` for a pinned section: GNU ld keeps it as well. -/
theorem Pinned.origin (h : Pinned raw dropped listed kept) {t : GcSection} (mem : t ∈ listed) (root : kept t) : Origin raw us b words (spot t) := by
  obtain ⟨old,f,s,called,holds,ms,index,lasts,name_⟩ := h.named t mem
  obtain ⟨word,header,alloc,same,candidate,asks⟩ := h.answer t mem old f s called holds ms index name_
  have test := (asks.mp root).2
  rw [SectionPins.root_exact word header alloc candidate,same.word,same.kind,same.flags,Aeneas.Std.Result.ok.injEq] at test
  simp only [SectionPins.pinned,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,ne_eq] at test
  obtain ⟨_,((keep | ⟨_,patch⟩) | ⟨note,flags⟩) | listed⟩ := test
  · exact .retained holds ms index lasts (.inl keep)
  · exact .named holds ms index lasts name_ (by rw [patch]; decide)
  · refine .retained holds ms index lasts (.inr ⟨note,?_⟩)
    have := congrArg (· &&& 0x200) flags
    simpa [Nat.and_assoc] using this
  · exact .named holds ms index lasts name_ (SectionPins.within_name _ listed)

/-- What the lookups of the command's words answer: a definition of the name, and what `__start_x` selects. -/
structure Worded (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ) (words : List (List Nat)) (defined : List Nat → Option GcSection)
    (selected : List Nat → List GcSection) : Prop where
  /-- The table of names has the global that the files' symbols of this name are bound to. -/
  finds : ∀ file old f sym y n w, Holds raw file old f → f.symbols[sym]? = some y → y.binding ≠ 0 → w ∈ words → Edited.base y.name = Edited.base w →
    Leads us b file sym n → Real us n → n.2 ≠ 0 → ∃ t, defined w = some t ∧ spot t = n
  found : ∀ w ∈ words ++ ["_init","_fini"].map LinkReserved.ascii, ∀ t, defined w = some t → ∃ file old f sym y, Holds raw file old f ∧
    f.symbols[sym]? = some y ∧ y.binding ≠ 0 ∧ Edited.base y.name = Edited.base w ∧ Leads us b file sym (spot t) ∧ Solid raw (spot t)
  /-- DT_INIT and DT_FINI name functions, no markers. -/
  picks : ∀ w ∈ words ++ ["_init","_fini"].map LinkReserved.ascii, ∀ t ∈ selected w, ∃ old f s called stop, Shows raw (spot t) old f s called ∧
    Edited.lasting s = true ∧ SectionBounds.spelling called stop ∈ words

/-- The roots that `named_roots` adds for these words. -/
def rootsOf (defined : List Nat → Option GcSection) (selected : List Nat → List GcSection) (words : List (List Nat)) : List GcSection :=
  words.flatMap fun w => (defined w).toList ++ selected w

variable {defined : List Nat → Option GcSection} {selected : List Nat → List GcSection} {asked : List (List Nat)}

/-- `asked` in `Graphed.marking`. -/
theorem Worded.first (h : Worded raw us b words defined selected) (all : ∀ w ∈ words, w ∈ asked) {file : Nat} {old : ByteArray} {f : FileInfo}
    {sym : Nat} {y : Objects.Symbol} {n : Place} (holds : Holds raw file old f) (row : f.symbols[sym]? = some y) (global : y.binding ≠ 0)
    (word : ∃ w ∈ words, Edited.base y.name = Edited.base w) (leads : Leads us b file sym n) (real : Real us n) (nonzero : n.2 ≠ 0) :
    ∃ t ∈ rootsOf defined selected asked, spot t = n := by
  obtain ⟨w,mem,spelled⟩ := word
  obtain ⟨t,found,is⟩ := h.finds file old f sym y n w holds row global mem spelled leads real nonzero
  exact ⟨t,List.mem_flatMap.mpr ⟨w,all w mem,by simp [found]⟩,is⟩

/-- `origin` in `Graphed.marking` for the roots of the command's words. -/
theorem Worded.origin (h : Worded raw us b words defined selected) (only_ : ∀ w ∈ asked, w ∈ words ++ ["_init","_fini"].map LinkReserved.ascii)
    {t : GcSection} (mem : t ∈ rootsOf defined selected asked) : Origin raw us b words (spot t) := by
  obtain ⟨w,mw,mem⟩ := List.mem_flatMap.mp mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨file,old,f,sym,y,holds,row,global,spelled,leads,solid⟩ := h.found w (only_ w mw) t (by simpa using mem)
    exact .word (only_ w mw) holds row global spelled (.defined leads solid)
  · obtain ⟨old,f,s,called,stop,shows,lasts,spelled⟩ := h.picks w (only_ w mw) t mem
    exact .asked shows lasts spelled

open bald_gc_closure (GcGraphView)
open bald_gc_closure.bald_gc_unwind (ArmedFdeGroup)
open ChaseWaiting (Kept)
variable {τ : Type} [bald_gc_closure.Foreign τ] [bald_gc_closure.Calls τ] {graph : GcGraphView}

/-- The tables of a program are as `Marking` says if the marks are the least set over the roots that the driver passes: functions of unwind records
(`frames`), the pinned sections, and those of the command's words. The entry point is among the words, so that `entry` adds nothing. -/
theorem Graphed.rooted (h : Graphed τ raw us b graph) (fixed : Fixed raw) {groups : List ArmedFdeGroup} {named : GcSection → GcSection → Prop}
    (waits : Waits raw us b groups named) {frames entry late_ : List GcSection} {marks : Set GcSection} {collectable : Place → Prop}
    {live : Nat → Nat → Bool} (least : marks = LateMarks.Least (fun s t => Kept groups s t ∨ t ∈ GcExpand.leads graph s)
      (fun m => {t | ∃ s ∈ m, named s t}) ({s | s ∈ frames} ∪ {s | s ∈ listed ∧ kept s} ∪ {s | s ∈ entry} ∪ {s | s ∈ late_}))
    (none_ : frames = []) (sub : ∀ s ∈ entry, s ∈ late_) (pins : Pinned raw (fun n => b.dropped n.1 n.2 = true) listed kept)
    (worded : Worded raw us b words defined selected) (all : ∀ w ∈ words, w ∈ asked)
    (only_ : ∀ w ∈ asked, w ∈ words ++ ["_init","_fini"].map LinkReserved.ascii) (late_is : late_ = rootsOf defined selected asked)
    (swept : Swept (Loaded raw) (Dead (fun n => b.dropped n.1 n.2 = true) collectable (fun n => ∃ s ∈ marks, spot s = n) (Describes raw)) us live)
    (loaded : ∀ n old f s called, Shows raw n old f s called → Edited.unwinds old f s = false → ¬Equivalence.Traced called → collectable n) :
    ∃ roots edges, Marking raw us b words roots edges collectable live := by
  subst none_ late_is
  refine ⟨_,_,h.marking fixed waits least ?_ ?_ ?_ swept loaded⟩
  · rintro s (((mem | mem) | mem) | mem)
    · cases mem
    · exact pins.origin mem.1 mem.2
    · exact worded.origin only_ (sub s mem)
    · exact worded.origin only_ mem
  · intro file old f sym y n holds row global word leads real nonzero _
    obtain ⟨t,mem,is⟩ := worded.first all holds row global word leads real nonzero
    exact ⟨t,.inr mem,is⟩
  · intro n old f s called shows safe why
    obtain ⟨t,mem,root,is⟩ := pins.first shows safe why
    exact ⟨t,.inl (.inl (.inr ⟨mem,root⟩)),is⟩

#print axioms Worded.first
#print axioms Worded.origin
#print axioms Graphed.rooted
#print axioms Pinned.first
#print axioms Pinned.origin
end BaldStage
