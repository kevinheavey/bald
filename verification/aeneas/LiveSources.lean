import LinkReferenceRows
import LinkReferenceTargets
import LinkReferenceLoading
import LinkMoved
import LinkReferenceCfi
import Batteries.Tactic.OpenPrivate

/-! Where the edges and roots of the reference's section GC come from in the input files. -/
namespace BaldStage.Sources
open Relr.Elf Relr.Elf.Objects LinkObjects LinkPlan LinkResolve LinkReference

/-- The relocation at this place of the file uses the name or the local symbol with this key. -/
def Uses (idx : Nat) (b : ByteArray) (f : Objects.FileInfo) (pos k : Nat) : Prop :=
  number b (pos+12) 4 ≠ 0 ∧
  ∃ sym, f.symbols[number b (pos+12) 4]? = some sym ∧
    k = if sym.binding = 0 then localKey idx (number b (pos+12) 4) else key sym.name

/-- A part that is section `s` of file number `idx`. -/
structure FromSection (mode : ReadMode) (idx : Nat) (b : ByteArray) (f : Objects.FileInfo) (s : Objects.Section) (p : Part) : Prop where
  read : readInfoAs 8 1 b = .ok f
  here : s ∈ f.sections.toList
  id : p.block.id = s.index + LinkIndex.stride * idx
  loaded : s.flags &&& 2 ≠ 0
  /-- It is not compressed. -/
  plain : s.flags &&& 0x800 = 0
  lasting : Edited.lasting s = true
  sites : ∀ a ∈ p.block.sites, a.owner = p.block.id ∧ ∀ k, a.key = some k → ∃ pos ∈ rowOffsets f s, Uses idx b f pos k
  markers : ∀ m ∈ p.block.markers, ∃ pos ∈ rowOffsets f s, Uses idx b f pos m.key
  order : p.block.linkOrder = orderedOwner idx s
  unwind : p.block.unwind = isUnwind p.name
  /-- It has no SHF_EXCLUDE. -/
  stays : s.flags &&& 0x80000000 = 0
  owned : s.flags &&& 0x80 ≠ 0 → s.link < f.sections.size
  retain : p.block.retain = true → s.flags &&& 0x200000 ≠ 0 ∨ s.kind = 7 ∧ s.flags = 2 ∨ (LinkArrays.family p.name).isSome ∨
    startup p.name s.flags = true
  slot : p.block.object.fileSlot = some idx
  groups : ∀ g ∈ p.block.object.sectionGroups, ∃ t ∈ f.sections.toList, t.kind = 17 ∧
    g.sections = (groupMembers b t).map (· + LinkIndex.stride * idx) ∧ ∀ n ∈ groupMembers b t, 0 < n ∧ n < f.sections.size
  /-- Its local symbols come first. -/
  sorted : ∀ sym, sym < f.symbols.size → orderedBindings f = true
  named : ∃ md, metadata idx b mode f = .ok md ∧ p.block.object = md.object ∧
    nameAt b md.strings (number b (number b 40 8 + s.index*64) 4) = .ok p.name
  /-- An unwind record names only functions, by the symbols of their sections. It is in no group and describes nothing as SHF_LINK_ORDER does. -/
  frames : p.block.unwind = true → p.block.markers = [] ∧ s.flags = 2 ∧
    (∀ pos ∈ rowOffsets f s, ∃ sym, f.symbols[number b (pos+12) 4]? = some sym ∧ sym.info = 3) ∧
    (∀ g ∈ p.block.object.sectionGroups, p.block.id ∉ g.sections) ∧ ∀ w ∈ f.sections.toList, w.flags &&& 0x80 ≠ 0 → w.link ≠ s.index
  /-- It has a CIE and its FDEs, or only an end mark. -/
  records : p.block.unwind = true → Cfi.valid b f s (rowOffsets f s) = true ∨ Cfi.terminator b s (tablesFor f s) = true

private theorem table_of {mode idx b f md} (static : Targets.Static mode) (ok : metadata idx b mode f = .ok md) :
    ∃ read, declarationTable idx b mode f read = .ok md := by
  obtain ⟨_,_,ok⟩ := bind_read ok
  simp only [Bool.false_eq_true,ite_false] at ok
  obtain ⟨md',made,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  rcases static with rfl | rfl <;> exact ⟨_,made⟩

private theorem group_members {flags idx b f t g} (ok : readGroupAs flags idx b f t = .ok g) :
    g.sections = (groupMembers b t).map (· + LinkIndex.stride * idx) ∧ ∀ n ∈ groupMembers b t, 0 < n ∧ n < f.sections.size := by
  unfold readGroupAs at ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,inside,ok⟩ := bind_read ok
  cases ok
  have inside := checked inside
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at inside
  exact ⟨rfl,inside.2⟩

private theorem object_facts {mode idx b f md} (static : Targets.Static mode) (ok : metadata idx b mode f = .ok md) :
    md.object.fileSlot = some idx ∧ ∀ g ∈ md.object.sectionGroups, ∃ t ∈ f.sections.toList, t.kind = 17 ∧
      g.sections = (groupMembers b t).map (· + LinkIndex.stride * idx) ∧ ∀ n ∈ groupMembers b t, 0 < n ∧ n < f.sections.size := by
  obtain ⟨read,ok⟩ := table_of static ok
  unfold declarationTable at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨gs,one,ok⟩ := bind_read ok
  obtain ⟨os,two,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  refine ⟨rfl,fun g mem => ?_⟩
  have header {comdat : Bool} {t : Objects.Section} (h : t ∈ groupHeaders b f comdat) : t ∈ f.sections.toList ∧ t.kind = 17 := by
    obtain ⟨here,kind⟩ := List.mem_filter.mp h
    simp only [Bool.and_eq_true,beq_iff_eq] at kind
    exact ⟨here,kind.1⟩
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨t,here,made⟩ := (read_map one g).mp mem
    exact ⟨t,(header here).1,(header here).2,group_members made⟩
  · obtain ⟨t,here,made⟩ := (read_map two g).mp mem
    exact ⟨t,(header here).1,(header here).2,group_members made⟩

private theorem local_first {mode idx b f md} (static : Targets.Static mode) (ok : metadata idx b mode f = .ok md) :
    ∀ sym, sym < f.symbols.size → orderedBindings f = true := by
  obtain ⟨read,ok⟩ := table_of static ok
  unfold declarationTable at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,first,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,sorted,_⟩ := bind_read ok
  have first := checked first
  have sorted := checked sorted
  have plain : (mode == .certificate) = false := by rcases static with rfl | rfl <;> rfl
  intro sym lt
  simp only [plain,Bool.false_or,Bool.or_eq_true] at sorted
  rcases sorted with zero | sorted
  · rw [zero] at first
    simp only [ite_true,Bool.and_eq_true,Array.isEmpty_iff] at first
    rw [first.1.2] at lt
    exact absurd lt (Nat.not_lt_zero _)
  · exact sorted

/-- The first symbol is empty, so no relocation with a key uses it. -/
private theorem kept_tidy {mode idx b f md} (static : Targets.Static mode) (ok : metadata idx b mode f = .ok md) : tidy b f = true := by
  obtain ⟨read,ok⟩ := table_of static ok
  unfold declarationTable at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,count,_⟩ := bind_read ok
  exact ((Bool.and_eq_true _ _).mp (checked count)).2

private theorem first_empty {mode idx b f md} (static : Targets.Static mode) (ok : metadata idx b mode f = .ok md) {sym : Objects.Symbol}
    (at_ : f.symbols[0]? = some sym) : sym.binding = 0 := by
  obtain ⟨read,ok⟩ := table_of static ok
  unfold declarationTable at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,first,_⟩ := bind_read ok
  have first := checked first
  split at first
  · simp only [Bool.and_eq_true,Array.isEmpty_iff] at first
    rw [first.1.2] at at_
    cases at_
  · have plain : (mode == .certificate) = false := by rcases static with rfl | rfl <;> rfl
    simp only [plain,Bool.false_or,at_,Option.any_some,nullEntry,Bool.and_eq_true,beq_iff_eq] at first
    unfold Objects.Symbol.binding
    rw [first.1.1.1.1.2]

private theorem key_uses {idx b f pos k} {sym : Objects.Symbol} (zero : ∀ sym : Objects.Symbol, f.symbols[0]? = some sym → sym.binding = 0)
    (found : f.symbols[number b (pos+12) 4]? = some sym) (named : rowKey .reference idx f (number b (pos+12) 4) sym = .ok k) : Uses idx b f pos k := by
  refine ⟨fun none_ => ?_,sym,found,row_key named⟩
  rw [none_] at found named
  unfold rowKey at named
  simp only [zero sym found,beq_self_eq_true,show (ReadMode.reference == .reference) = true from rfl,Bool.and_self,ite_true] at named
  obtain ⟨_,bad,_⟩ := bind_read named
  have := checked bad
  simp at this

private theorem row_uses {mode idx b f s id pos r} (zero : ∀ sym : Objects.Symbol, f.symbols[0]? = some sym → sym.binding = 0) (static : Targets.Static mode)
    (ok : (match (generalizing := false) mode with
      | .pic => picRow idx b f s id
      | .picRuntime => picRuntimeRow idx b f s id
      | .runtime => runtimeRow idx b f s id
      | _ => readRow mode idx b f s id) pos = .ok r) :
    ∃ a, r = .inl a ∧ a.owner = id ∧ ∀ k, a.key = some k → Uses idx b f pos k := by
  have plain {r} (ok : readRow .reference idx b f s id pos = .ok r) :
      ∃ a, r = .inl a ∧ a.owner = id ∧ ∀ k, a.key = some k → Uses idx b f pos k := by
    unfold readRow at ok
    dsimp only at ok
    split at ok
    case h_2 => cases ok
    rename_i sym found
    obtain ⟨kind,_,ok⟩ := bind_read ok
    obtain ⟨_,_,ok⟩ := bind_read ok
    split at ok
    · cases ok
      exact ⟨_,rfl,rfl,fun _ h => nomatch h⟩
    · obtain ⟨k,named,ok⟩ := bind_read ok
      simp only [show (ReadMode.reference == .certificate) = false from rfl,
        show (ReadMode.reference == .reference) = true from rfl,classify,Bool.false_and,Bool.false_eq_true,
        ite_false,ite_true,pure,Except.pure,Except.ok.injEq] at ok
      subst ok
      exact ⟨_,rfl,rfl,fun k' same => Option.some.inj same ▸ key_uses zero found named⟩
  rcases static with rfl | rfl
  · exact plain ok
  · dsimp only at ok
    unfold runtimeRow at ok
    dsimp only at ok
    split at ok
    case h_2 => cases ok
    rename_i sym found
    obtain ⟨_,_,ok⟩ := bind_read ok
    split at ok
    · obtain ⟨_,_,ok⟩ := bind_read ok
      exact plain ok
    · obtain ⟨_,_,ok⟩ := bind_read ok
      obtain ⟨k,named,ok⟩ := bind_read ok
      obtain ⟨_,_,ok⟩ := bind_read ok
      cases ok
      exact ⟨_,rfl,rfl,fun k' same => Option.some.inj same ▸ key_uses zero found named⟩

private theorem sites_use {mode idx b f s id sites sizes} (zero : ∀ sym : Objects.Symbol, f.symbols[0]? = some sym → sym.binding = 0) (static : Targets.Static mode)
    (ok : readSites mode idx b f s id (tablesFor f s) (rowOffsets f s) = .ok (sites,sizes)) :
    ∀ a ∈ sites, a.owner = id ∧ ∀ k, a.key = some k → ∃ pos ∈ rowOffsets f s, Uses idx b f pos k := by
  unfold readSites at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok
    cases ok
    simp
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨rows,read,ok⟩ := bind_read ok
  cases ok
  intro a mem
  unfold completeSites at mem
  rcases List.mem_append.mp mem with row | lit
  · obtain ⟨r,here,left⟩ := List.mem_filterMap.mp row
    obtain ⟨pos,at_,made⟩ := (read_map read r).mp here
    obtain ⟨c,rfl,owner,uses⟩ := row_uses zero static made
    cases left
    refine ⟨owner,fun k same => ⟨pos,?_,uses k same⟩⟩
    rcases static with rfl | rfl <;> exact (List.mem_filter.mp at_).1
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp lit
    exact ⟨rfl,fun _ h => nomatch h⟩

private theorem markers_use {mode idx b f s ms} (zero : ∀ sym : Objects.Symbol, f.symbols[0]? = some sym → sym.binding = 0) (static : Targets.Static mode)
    (ok : readMarkers mode idx b f s (rowOffsets f s) = .ok ms) :
    ∀ m ∈ ms, ∃ pos ∈ rowOffsets f s, Uses idx b f pos m.key := by
  have ok : (markersIn b s (rowOffsets f s)).mapM (readMarker idx b f) = .ok ms := by
    rcases static with rfl | rfl <;> exact ok
  intro m mem
  obtain ⟨pos,at_,made⟩ := (read_map ok m).mp mem
  refine ⟨pos,(List.mem_filter.mp at_).1,?_⟩
  unfold readMarker at made
  dsimp only at made
  split at made
  case h_2 => cases made
  rename_i sym found
  obtain ⟨k,named,made⟩ := bind_read made
  cases made
  exact key_uses zero found named

open private inputMask from LinkObjects in
private theorem not_compressed {mode b f} {s : Objects.Section} (static : Targets.Static mode) (ok : validFlags mode b f s = true) :
    s.flags &&& 0x800 = 0 := by
  have ok : (s.flags &&& inputMask mode b s) = s.flags := by
    rcases static with rfl | rfl <;> simp only [validFlags,Bool.and_eq_true,beq_iff_eq] at ok <;> exact ok.2
  have mask : inputMask mode b s &&& 0x800 = 0 := by
    unfold inputMask
    dsimp only
    split <;> split <;> decide
  rw [← ok,Nat.and_assoc,mask,Nat.and_zero]

private theorem has_contents {b f} {s : Objects.Section} (file : readInfoAs 8 1 b = .ok f) (here : s ∈ f.sections.toList)
    (kind : s.kind ∈ [1,7,8,14,15,16,Cfi.x86Unwind]) : Edited.lasting s = true := by
  have some_ : s.index ≠ 0 := by
    have := (input_extent file here (by intro zero; rw [zero] at kind; revert kind; decide)).1
    omega
  unfold Edited.lasting Objects.Section.relocations
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  have some_ : (s.index != 0) = true := bne_iff_ne.mpr some_
  rcases kind with h | h | h | h | h | h | h <;> rw [h,some_] <;> decide

private theorem part_origin {mode idx b f md s p extra} (static : Targets.Static mode) (file : readInfoAs 8 1 b = .ok f)
    (meta_ : metadata idx b mode f = .ok md) (here : s ∈ f.sections.toList)
    (ok : readPart idx b mode f md s = .ok (some (p,extra))) : FromSection mode idx b f s p := by
  unfold readPart partFrom at ok
  split at ok
  · cases ok
  rename_i kept
  obtain ⟨name,called,ok⟩ := bind_read ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok
    cases ok
  obtain ⟨_,types,ok⟩ := bind_read ok
  obtain ⟨⟨sites,sizes⟩,read,ok⟩ := bind_read ok
  obtain ⟨ms,marks,ok⟩ := bind_read ok
  cases ok
  have zero : ∀ sym : Objects.Symbol, f.symbols[0]? = some sym → sym.binding = 0 := fun sym at_ => first_empty static meta_ at_
  have types := checked types
  simp only [Bool.and_eq_true] at types
  refine ⟨file,here,rfl,fun h => kept (by simp [h]),?_,?_,sites_use zero static read,markers_use zero static marks,rfl,rfl,?_,fun order => ?_,fun h => ?_,
    (object_facts static meta_).1,(object_facts static meta_).2,local_first static meta_,⟨md,meta_,rfl,called⟩,?_,fun frame => ?_⟩
  · have flags := types.1.1.2
    exact not_compressed static flags
  · refine has_contents file here ?_
    have kinds := types.1.1.1
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at kinds
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rcases kinds with (((h | h) | h) | h) | h
    · exact .inl h
    · exact .inr (.inr (.inl h.2))
    · exact .inr (.inl h.1.1.1.2)
    · exact .inr (.inr (.inr (.inr (.inr (.inr h.1.2)))))
    · have h := h.2
      simp only [LinkArrays.valid,LinkArrays.isArray,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
      rcases h.1.1.1.1.1.1 with (h | h) | h <;> simp [h]
  · have not_ : (mode != .certificate) = true := by rcases static with rfl | rfl <;> rfl
    exact Decidable.byContradiction fun out => kept (by simp [excluded,out,not_])
  · have flags : orderedOk b f s = true := by
      have := types.1.1.2
      rcases static with rfl | rfl <;> simp only [validFlags,Bool.and_eq_true] at this <;> exact this.1
    unfold orderedOk at flags
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at flags
    have few : 0 < f.sections.size := by
      have := List.length_pos_of_mem here
      simpa using this
    rcases flags with no | ⟨_,zero | owner⟩
    · exact absurd no order
    · omega
    · obtain ⟨_,at_,_⟩ := (Option.any_eq_true _ _).mp owner
      exact (Array.getElem?_eq_some_iff.mp at_).choose
  rotate_left 2
  · change isUnwind name = true at frame
    have valid := types.2
    simp only [frame,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true] at valid
    rcases valid with (valid | last) | stream
    · exact .inl valid
    · exact .inr last.2
    · rcases static with rfl | rfl <;> cases stream.1
  rotate_right
  · intro frame
    change isUnwind name = true at frame
    have no : (mode == .picRuntime) = false := by rcases static with rfl | rfl <;> rfl
    have valid := types.2
    have alone := types.1.2
    simp only [frame,Bool.not_true,Bool.false_or,no,Bool.false_and,Bool.or_false,Bool.or_eq_true] at valid alone
    unfold solitary at alone
    simp only [Bool.and_eq_true] at alone
    have rows : s.flags = 2 ∧ ∀ pos ∈ rowOffsets f s, number b (pos+8) 4 = 2 ∧
        ∃ sym, f.symbols[number b (pos+12) 4]? = some sym ∧ sym.info = 3 := by
      rcases valid with valid | last
      · simp only [Cfi.valid,Bool.and_eq_true,beq_iff_eq] at valid
        refine ⟨valid.1.1.1.2,fun pos mem => ?_⟩
        obtain ⟨_,sym,_,_,_,_,_,_,_,_,_,two,_,row,info,_⟩ := Frame.entry (Frame.chain.mp valid.2) mem
        exact ⟨two,sym,row,info⟩
      · have last := ((Bool.and_eq_true _ _).mp last).2
        simp only [Cfi.terminator,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at last
        refine ⟨last.1.1.1.1.1.2,fun pos mem => ?_⟩
        have empty := last.1.2
        simp [rowOffsets,empty,offsetsOf] at mem
    refine ⟨?_,rows.1,fun pos mem => (rows.2 pos mem).2,fun g mg inside => ?_,fun w mw order link => ?_⟩
    · have none_ : markersIn b s (offsetsOf (tablesFor f s)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun pos mem => ?_
        have two := (rows.2 pos mem).1
        simp [skipRow,two]
      rcases static with rfl | rfl <;> (simp only [readMarkers,none_] at marks; exact (Except.ok.inj marks).symm)
    · have := List.all_eq_true.mp alone.1 g mg
      simp only [Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] at this
      exact this inside
    · obtain ⟨k,lt,rfl⟩ := List.getElem_of_mem mw
      have := Array.all_eq_true.mp alone.2 k (by simpa using lt)
      simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at this
      rcases this with no | no
      · exact order no
      · exact no link
  have hook : (mode == .picRuntime) = false := by rcases static with rfl | rfl <;> rfl
  simp only [hook,Bool.false_and,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with (h | h) | h
  · simp only [retainedFlag,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at h
    rcases h with (h | array) | note
    · exact .inl h
    · refine .inr (.inr (.inl ?_))
      have kinds := types.1.1.1
      rw [Bool.or_eq_true] at kinds
      rcases kinds with kinds | valid
      · exfalso
        simp only [LinkArrays.isArray,Bool.or_eq_true,beq_iff_eq] at array
        simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at kinds
        unfold Cfi.x86Unwind at kinds
        omega
      · simp only [LinkArrays.valid,Bool.and_eq_true] at valid
        have := valid.2.1.1.1.1.2
        revert this
        cases LinkArrays.family name <;> simp
    · refine .inr (.inl ⟨note,?_⟩)
      have kinds := types.1.1.1
      simp only [LinkArrays.valid,LinkArrays.isArray,Cfi.x86Unwind,note,Bool.or_eq_true,Bool.and_eq_true] at kinds
      simp only [LinkNote.valid,Bool.and_eq_true,beq_iff_eq] at kinds
      simp at kinds
      grind
  · refine .inr (.inr (.inl ?_))
    unfold LinkArrays.family LinkArrays.classify
    have := h.2
    revert this
    cases LinkArrays.modern name <;> cases LinkArrays.legacy name <;> simp
  · exact .inr (.inr (.inr h.1.2))

/-- Every part of a link is storage for a COMMON symbol or a section of an input file. -/
theorem part_source {reg arc opt mode i ps xs} (static : Targets.Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs)) :
    ∀ p ∈ ps, (∃ c ∈ allocations (unmasked i), p = commonPart opt c) ∨
      ∃ idx b f s, (idx,b) ∈ (reg ++ arc).indexed ∧ FromSection mode idx b f s p := by
  obtain ⟨units,loaded,more⟩ := bind_read ok
  obtain ⟨live,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨rfl,rfl,rfl⟩ := assembled
  intro p mem
  rcases List.mem_append.mp mem with orig | common
  · obtain ⟨q,origin,rfl⟩ := List.mem_map.mp orig
    obtain ⟨u,um,present⟩ := List.mem_flatMap.mp origin
    obtain ⟨⟨idx,b⟩,file,parsed⟩ := (read_map mapped _).mp um
    obtain ⟨_,_,_,_,_,_,full,empty⟩ := input_facts parsed
    have take : live idx = true := by
      cases h : live idx with
      | false => rw [empty h] at present; contradiction
      | true => rfl
    obtain ⟨⟨unit,sizes⟩,read,rest⟩ := bind_read (full take)
    obtain ⟨_,_,h⟩ := bind_read rest
    change Except.ok (ε := String) unit = _ at h
    cases h
    obtain ⟨f,whole,rest⟩ := bind_read read
    obtain ⟨md,meta_,rest⟩ := bind_read rest
    obtain ⟨rows,mapped,h⟩ := bind_read rest
    have same : (mode == .picRuntime) = false := by rcases static with rfl | rfl <;> rfl
    simp only [same,Bool.false_eq_true,ite_false,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨⟨q,extra⟩,m,rfl⟩ := List.mem_map.mp present
    obtain ⟨s,here,made⟩ := (read_map mapped _).mp (by simpa using m : some (q,extra) ∈ rows)
    have o := part_origin static whole meta_ here made
    exact .inr ⟨idx,b,f,s,file,⟨o.read,o.here,o.id,o.loaded,o.plain,o.lasting,o.sites,o.markers,o.order,o.unwind,o.stays,o.owned,o.retain,o.slot,o.groups,o.sorted,o.named,o.frames,o.records⟩⟩
  · obtain ⟨c,here,rfl⟩ := List.mem_map.mp common
    exact .inl ⟨c,here,rfl⟩

/-- Where the reference finds the names of sections. -/
theorem names_of {mode idx b f md} (static : Targets.Static mode) (ok : metadata idx b mode f = .ok md) :
    f.sections[sectionNames b]? = some md.strings := by
  obtain ⟨read,ok⟩ := table_of static ok
  unfold declarationTable at ok
  split at ok
  case h_2 => cases ok
  rename_i strings at_
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  exact at_

/-- The reference reads every file of a request. -/
theorem all_read {reg arc opt mode i ps xs} (ok : decodeWith reg arc opt mode = .ok (i,ps,xs)) {idx : Nat} {b : ByteArray}
    (member : (reg ++ arc)[idx]? = some b) : ∃ f, readInfoAs 8 1 b = .ok f := by
  obtain ⟨units,loaded,_⟩ := bind_read ok
  obtain ⟨live,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,slot⟩ := read_slots mapped
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp (List.mk_mem_indexed_iff_getElem?.mpr member)
  obtain ⟨u,_,parsed⟩ := slot k _ at_
  obtain ⟨f,_,file,_⟩ := input_facts parsed
  exact ⟨f,file⟩

/-- The local symbols of every selected file come first, no section is in two groups, and no relocation changes a table. -/
theorem selected_sorted {reg arc opt mode i ps xs} (static : Targets.Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs))
    {idx : Nat} {b : ByteArray} (member : (reg ++ arc)[idx]? = some b) (chosen : some idx ∈ (select i).map Object.fileSlot)
    {f : Objects.FileInfo} (read : readInfoAs 8 1 b = .ok f) : (∀ sym, sym < f.symbols.size → orderedBindings f = true) ∧
      tidy b f = true := by
  obtain ⟨units,loaded,more⟩ := bind_read ok
  obtain ⟨live,mapped,active⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  rw [assembled.1] at active
  obtain ⟨_,slot⟩ := read_slots mapped
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp (List.mk_mem_indexed_iff_getElem?.mpr member)
  obtain ⟨u,_,parsed⟩ := slot k _ at_
  obtain ⟨_,_,_,_,_,_,full,_⟩ := input_facts parsed
  obtain ⟨⟨unit,sizes⟩,made,_⟩ := bind_read (full (active idx chosen))
  obtain ⟨f',whole,made⟩ := bind_read made
  obtain ⟨md,meta_,_⟩ := bind_read made
  cases read.symm.trans whole
  exact ⟨local_first static meta_,kept_tidy static meta_⟩

#print axioms part_source
#print axioms selected_sorted
end BaldStage.Sources
