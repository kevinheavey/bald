import DynTables

/-! The sections of the notes that Bald writes itself, the merged properties of the processor features and the build ID, and of the unwind records with their
search table. This is for x86-64 links where no output section has the name of one of them yet. -/
open Aeneas Aeneas.Std Result AllPaths
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace OwnSeats
open bald_layout_dyn PayloadSections GotSizes LayoutSeats CopyPlaces
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
variable {σ : Type} [Foreign σ]

private theorem free : bald_output_section_bits.ScriptInputPolicy.subalign 0#u8 = ok none := by
  unfold bald_output_section_bits.ScriptInputPolicy.subalign bald_output_section_bits.SUBALIGN_UNIT bald_output_section_bits.TYPE_STATES bald_output_section_bits.OWN_TYPE
  have a : (15#u8 + 2#u8 : Result Std.U8) = ok 17#u8 := by with_unfolding_all rfl
  have b : (2#u8 * 17#u8 : Result Std.U8) = ok 34#u8 := by with_unfolding_all rfl
  have c : (0#u8 / 34#u8 : Result Std.U8) = ok 0#u8 := by with_unfolding_all rfl
  simp only [a,b,c,bind_ok]
  rfl

/-- The alignment of a note, if no script has asked for another one. -/
theorem annotated {s t : OutputSection} {a : Std.U64} (own : s.script_input_policy = 0#u8) (run : s.set_metadata_alignment a = ok t) :
    t.name = s.name ∧ t.size = s.size ∧ t.align = core.cmp.impls.OrdU64.max s.align a ∧ t.flags = s.flags ∧ t.sh_type = s.sh_type := by
  unfold OutputSection.set_metadata_alignment at run
  obtain ⟨_,_,run⟩ := ParseRun.bind_ok.1 run
  obtain ⟨_,_,run⟩ := ParseRun.bind_ok.1 run
  rw [own,free] at run
  simp only [lift,bind_ok] at run
  cases ParseRun.same run
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- A section with a new name is the last one, empty, and no script asks anything of it. -/
theorem fresh_ {before mid : OutSecs} {n : Slice Std.U8} {f ty k} (h : Found before mid n f ty k) (fresh : Fresh before n.val) {s : OutputSection} (at_ : mid.secs.val[k.val]? = some s) :
    s.size = 0#u64 ∧ s.sh_type = ty ∧ s.script_input_policy = 0#u8 := by
  obtain ⟨t,x,name_,new⟩ := h.here
  obtain rfl : t = s := Option.some.inj (x.symm.trans at_)
  have out : before.secs.val.length ≤ k.val := by
    by_contra lt
    obtain ⟨u,y,a⟩ := h.kept k.val _ (List.getElem?_eq_getElem (by omega))
    obtain rfl : u = t := Option.some.inj (y.symm.trans at_)
    exact fresh k.val _ (List.getElem?_eq_getElem (by omega)) (by rw [← a.2.2.1,name_])
  obtain ⟨size,-,-,type_⟩ := new out
  refine ⟨size,type_,(h.asks _ _ at_).resolve_right ?_⟩
  rintro ⟨u,y,-⟩
  have := (List.getElem?_eq_some_iff.mp y).1
  omega

private theorem note_bytes : bald_elf_types.SHT_NOTE ≠ bald_elf_types.SHT_NOBITS := by
  unfold bald_elf_types.SHT_NOTE bald_elf_types.SHT_NOBITS; decide

private theorem header : bald_layout_script_types.own_sections.NOTE_HEADER.val = 16 := by unfold bald_layout_script_types.own_sections.NOTE_HEADER; rfl

/-- The properties of the processor features have a section of their own, aligned to 8 bytes. -/
theorem properties {before : OutSecs} (mode : before.append_descriptions = false) (names : Names before) (room : before.secs.val.length < 2^32)
    (fresh : Fresh before (text ".note.gnu.property")) (size : Std.U64) (few : 16 + size.val < 2^64) :
    Every (bald_layout_script_types.own_sections.properties_note before bald_elf_types.SHT_NOTE false size) fun r =>
      Makes before r.2 [(.properties,text ".note.gnu.property",16+size.val,8)] [r.1] := by
  unfold bald_layout_script_types.own_sections.properties_note
  simp only [allocated,bytes_,bind_ok,Bool.false_eq_true,ite_false]
  refine Every.step fun ⟨k,o⟩ get => Every.step fun ⟨old,back⟩ write => Every.step fun new made => Every.step fun total sum => Every.value ?_
  have found := plain mode names room _ _ _ (flat _ (by simp) (by simp)) _ get
  obtain ⟨at_,put⟩ := changed _ _ write
  obtain ⟨-,type_,policy⟩ := fresh_ found fresh at_
  obtain ⟨x,-,z,v,w⟩ := (fun own => annotated own made) policy
  have total_ : total.val = 16 + size.val := plus header (by omega) (by first | exact .inl sum | exact .inr sum)
  have t := found.table at_ (new := {new with size := total}) x z (.inl v) (.inl (w.trans type_.symm)) (put _)
  have := single .properties t (by decide) (by decide) note_bytes fun _ => rfl
  rw [← total_]
  exact this

/-- So has the build ID, aligned to 4 bytes. -/
theorem identity {before : OutSecs} (mode : before.append_descriptions = false) (names : Names before) (room : before.secs.val.length < 2^32)
    (fresh : Fresh before (text ".note.gnu.build-id")) (lld : Bool) (size : Std.U64) (few : 16 + size.val < 2^64) :
    Every (bald_layout_script_types.own_sections.build_id_note before lld size) fun r =>
      Makes before r.2 [(.identity,text ".note.gnu.build-id",16+size.val,4)] [r.1] := by
  unfold bald_layout_script_types.own_sections.build_id_note
  simp only [allocated,bytes_,bind_ok]
  refine Every.step fun ⟨o,k⟩ get => Every.step fun ⟨old,back⟩ write => Every.step fun new made => Every.step fun part sum => Every.step fun total sum2 => Every.value ?_
  have found : ∃ n : Slice Std.U8, n.val = text ".note.gnu.build-id" ∧ Found before o n 2#u64 bald_elf_types.SHT_NOTE k := by
    split at get
    · obtain ⟨⟨_,_⟩,get,e⟩ := ParseRun.bind_ok.1 get
      cases ParseRun.same e
      exact ⟨_,by decide,plain mode names room _ _ _ (flat _ (by simp) (by simp)) _ get⟩
    · obtain ⟨⟨_,_⟩,get,e⟩ := ParseRun.bind_ok.1 get
      cases ParseRun.same e
      exact ⟨_,by decide,payload mode names room _ _ _ (flat _ (by simp) (by simp)) _ get⟩
  obtain ⟨n,name_,found⟩ := found
  obtain ⟨at_,put⟩ := changed _ _ write
  obtain ⟨empty,-,policy⟩ := fresh_ found (name_ ▸ fresh) at_
  obtain ⟨x,y,z,v,w⟩ := (fun own => annotated own made) policy
  have part_ : part.val = 16 + size.val := plus header (by omega) (by first | exact .inl sum | exact .inr sum)
  have total_ : total.val = 0 + part.val := plus (a := new.size) (by rw [y,empty]; rfl) (by omega) (by first | exact .inl sum2 | exact .inr sum2)
  have t := found.table at_ (new := {new with size := total}) x z (.inl v) (.inl w) (put _)
  have := single .identity t (by decide) (by decide) note_bytes fun _ => rfl
  rw [← part_,← Nat.zero_add part.val,← total_,← name_]
  exact this

/-- The unwind records have a section of their own, which has its usual name. -/
theorem frames {before : OutSecs} (mode : before.append_descriptions = false) (names : Names before) (room : before.secs.val.length < 2^32)
    (fresh : Fresh before (text ".eh_frame")) (ty : Std.U32) (bytes : ty ≠ bald_elf_types.SHT_NOBITS) (size align : Std.U64) (pos : align.val ≠ 0) :
    Every (bald_layout_script_types.own_sections.frames before ty size align) fun r =>
      r.1.2 = true ∧ DynTables.Open before r.2 1 ∧ Makes before r.2 [(.frames,text ".eh_frame",size.val,align.val)] [r.1.1] := by
  unfold bald_layout_script_types.own_sections.frames
  simp only [allocated,bytes_,bind_ok]
  refine Every.step fun ⟨k,o⟩ get => Every.step fun ⟨old,back⟩ write => Every.step fun new made => Every.step fun called same => Every.step fun b is => Every.value ?_
  have found := home mode names room _ _ _ (flat _ (by simp) (by simp)) _ get
  obtain ⟨at_,put⟩ := changed _ _ write
  obtain ⟨-,type_,-⟩ := fresh_ found fresh at_
  obtain ⟨x,y,z,v,w⟩ := generated made
  have t := found.table at_ (new := new) x z (.inl v) (.inl (w.trans type_.symm)) (put _)
  rw [show new.size = size from y] at t
  refine ⟨?_,DynTables.Open.next ⟨mode,names,Nat.le_refl _⟩ t,single .frames t (by decide) pos bytes⟩
  obtain ⟨s,there,name_,-⟩ := found.here
  obtain rfl : s = old := Option.some.inj (there.symm.trans at_)
  cases ParseRun.same (show ok new.name = ok called from same)
  rw [x,name_] at is
  have yes : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 (Array.make 9#usize [46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8]).to_slice
      (Array.make 9#usize [46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8]) = ok true := by
    simp [core.array.equality.SliceArray.eq,Array.to_slice,Array.make,List.allM]
    rfl
  exact (ParseRun.same (is.symm.trans yes) : b = true)

/-- So has their search table. -/
theorem index {before : OutSecs} (mode : before.append_descriptions = false) (names : Names before) (room : before.secs.val.length < 2^32) (size : Std.U64) :
    Every (bald_layout_script_types.own_sections.frame_index before size) fun r => Makes before r.2 [(.frameIndex,text ".eh_frame_hdr",size.val,4)] [r.1] := by
  unfold bald_layout_script_types.own_sections.frame_index
  simp only [allocated,bytes_,bind_ok]
  refine Every.step fun ⟨k,o⟩ get => Every.step fun ⟨old,back⟩ write => Every.step fun new made => Every.value ?_
  have found := home mode names room _ _ _ (flat _ (by simp) (by simp)) _ get
  exact single .frameIndex (DynTables.put found write made) (by decide) (by decide) (by unfold bald_elf_types.SHT_PROGBITS bald_elf_types.SHT_NOBITS; decide)

#print axioms properties
#print axioms identity
#print axioms frames
#print axioms index
end OwnSeats
