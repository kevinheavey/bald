import MachoCutWhole
import MachoLinkBaldCuts

/-! What kind of section Bald takes a section for, and which ones it may cut. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input LinkBytes ParseRun ControlFlow
open MachoInput (Orderly sectionOf nameOf Padded new_ok same_bytes type_same zero_is)
open MachoLink.Bald (stringObjects large Cuttable Held)
open bald_macho_section_name (SectionName)
namespace MachoCut
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem bytes_inj {a b : List Std.U8} (h : bytes a = bytes b) : a = b := by
  have h := congrArg (fun x : ByteArray => x.data.toList.map UInt8.toNat) h
  simp only [bytes,List.data_toByteArray,List.map_map] at h
  refine List.map_injective_iff.mpr ?_ h
  intro x y e
  apply UScalar.eq_of_val_eq
  simpa [raw] using e

theorem same_name {g l : SectionName} {b : List Std.U8} (tidy : ∃ b, Padded b g.val) (hl : Padded b l.val) {r} (h : SectionName.Insts.CoreCmpPartialEqSectionName.eq g l = ok r) :
    r = true ↔ nameOf g = CoreLink.spell (bytes b) := by
  unfold SectionName.Insts.CoreCmpPartialEqSectionName.eq at h
  have eq := same ((same_bytes g l).symm.trans h)
  subst eq
  obtain ⟨c,hg⟩ := tidy
  have g_ : nameOf g = CoreLink.spell (bytes c) := by
    unfold nameOf MachoInput.named
    rw [hg.upto]
  rw [decide_eq_true_iff,g_]
  constructor
  · intro e
    rw [e] at hg
    rw [← hg.upto,hl.upto]
  · intro e
    have e := congrArg CoreLink.plain e
    rw [CoreLink.plain_spell,CoreLink.plain_spell] at e
    have : c = b := bytes_inj e
    subst this
    exact hg.same hl (by simp)
  

/-- What a literal of the Rust is. -/
def Literal (n : String) (l : List Std.U8) : Prop := l.length ≤ 16 ∧ 0#u8 ∉ l ∧ CoreLink.spell (bytes l) = n

theorem literal_val (s : String) (h : s.toByteArray.size ≤ Std.U32.max) : Slice.val (toStr s h) = s.toByteArray.toList.map fun x => ⟨BitVec.ofFin (x.toFin : Fin (2^8))⟩ := by
  simp [toStr]

macro "literal" : tactic => `(tactic| (rw [literal_val]; unfold Literal; decide +kernel))

theorem literal_ok {x : Str} {n : String} (lit : Literal n (Slice.val x)) {g : SectionName}
    (tidy : ∃ b, Padded b g.val) {r} (h : SectionName.Insts.CoreCmpPartialEqShared0Str.eq g x = ok r) : r = true ↔ nameOf g = n := by
  unfold SectionName.Insts.CoreCmpPartialEqShared0Str.eq SectionName.Insts.CoreCmpPartialEqStr.eq at h
  peel h with o made
  obtain ⟨l,rfl,hl⟩ := new_ok (by rfl) lit.1 lit.2.1 made
  have h : SectionName.Insts.CoreCmpPartialEqSectionName.eq g l = ok r := h
  rw [← lit.2.2]
  exact same_name tidy hl h

theorem linker_ok {d : List Std.U8} {s : MachoSection} (good : Orderly d s) {b} (h : s.in_segment bald_macho_types.Segment.Ld = ok b) : b = true ↔ (sectionOf d s).segment = "__LD" := by
  unfold MachoSection.in_segment at h
  dsimp only at h
  peel h with l made
  unfold MachoSection.in_segment.LD SectionName.literal at made
  peel made with o new
  have lit : Literal "__LD" (Slice.val (toStr "__LD")) := by literal
  obtain ⟨g,rfl,hg⟩ := new_ok (by rfl) lit.1 lit.2.1 new
  cases same made
  have := same_name good.names.1 hg h
  rwa [lit.2.2] at this

theorem frames_ok {d : List Std.U8} {s : MachoSection} (good : Orderly d s) {b} (h : s.is_section bald_macho_types.SectionKind.EhFrame = ok b) : b = true ↔ (sectionOf d s).name = "__eh_frame" := by
  unfold MachoSection.is_section bald_macho_types.SectionKind.name at h
  peel h with o e
  cases same e
  exact literal_ok (by literal) good.names.2 h

theorem type_is {s : MachoSection} {t} (h : s.sect_type = ok t) : t.val = s.flags.val % 256 := by
  unfold MachoSection.sect_type at h
  rw [← same h]; exact type_same _

theorem number_is {t : Std.U32} {o} (h : number_size t = ok o) : (∃ w, o = some w ∧ (t.val,w.val) ∈ [(3,4),(4,8),(0xe,16)]) ∨ (o = none ∧ t.val ∉ [3,4,0xe]) := by
  unfold number_size at h
  split at h <;> cases same h
  · exact .inl ⟨_,rfl,by decide⟩
  · exact .inl ⟨_,rfl,by decide⟩
  · exact .inl ⟨_,rfl,by decide⟩
  · rename_i a b c
    refine .inr ⟨rfl,fun m => ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with e | e | e
    · exact a (UScalar.eq_of_val_eq e)
    · exact b (UScalar.eq_of_val_eq e)
    · exact c (UScalar.eq_of_val_eq e)

theorem cstring_is : bald_macho_types.S_CSTRING_LITERALS.val = 2 := by unfold bald_macho_types.S_CSTRING_LITERALS; rfl

theorem literals_ok {s : MachoSection} {b} (h : offsets.holds_literals s = ok b) : b = true ↔ s.flags.val % 256 ∈ [2,3,4,0xe] := by
  unfold offsets.holds_literals at h
  peel h with t e1
  have e1 := type_is e1
  rw [← e1]
  rcases tested h with ⟨yes,h⟩ | ⟨no,h⟩
  · cases same h
    rw [yes,cstring_is]; simp
  · have no : t.val ≠ 2 := fun e => no (UScalar.eq_of_val_eq (e.trans cstring_is.symm))
    peel h with o e2
    cases same h
    rcases number_is e2 with ⟨w,rfl,m⟩ | ⟨rfl,m⟩
    · simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m ⊢
      simp
      omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m ⊢
      simp
      omega

/-- The names that decide how a section is cut. -/
theorem objects_ok {d : List Std.U8} {s : MachoSection} (good : Orderly d s) {b} (h : offsets.holds_string_objects s = ok b) : b = true ↔ stringObjects (sectionOf d s) ∧ s.flags.val % 256 ∉ [2,3,4,0xe] := by
  unfold offsets.holds_string_objects at h
  peel h with b1 e1
  have e1 := literal_ok (n := "__cfstring") (by literal) good.names.2 e1
  unfold stringObjects sectionOf
  dsimp only
  rcases tested h with ⟨yes,h⟩ | ⟨no,h⟩
  · peel h with b2 e2
    have e2 := literal_ok (n := "__DATA") (by literal) good.names.1 e2
    rcases tested h with ⟨yes2,h⟩ | ⟨no,h⟩
    · peel h with b3 e3
      have e3 := zero_is e3
      rw [← e3]
      rcases tested h with ⟨yes3,h⟩ | ⟨no3,h⟩
      · cases same h
        exact Iff.intro (fun w => by cases w) (fun w => by rw [yes3] at w; exact absurd w.1.2.2 (by simp))
      · peel h with b4 e4
        have e4 := literals_ok e4
        cases same h
        cases b4 with
        | true => exact Iff.intro (fun w => by cases w) (fun w => absurd (e4.mp rfl) w.2)
        | false => exact Iff.intro (fun _ => ⟨⟨e2.mp yes2,e1.mp yes,by simpa using no3⟩,mt e4.mpr (by simp)⟩) (fun _ => rfl)
    · cases same h
      exact Iff.intro (fun w => by cases w) (fun w => absurd (e2.mpr w.1.1) no)
  · cases same h
    exact Iff.intro (fun w => by cases w) (fun w => absurd (e1.mpr w.1.2.1) no)

theorem large_ok {d : List Std.U8} {s : MachoSection} {b} (h : offsets.is_large_bss s = ok b) : b = true ↔ large (sectionOf d s) := by
  unfold offsets.is_large_bss at h
  peel h with z e1
  have e1 := zero_is e1
  show _ ↔ MachoLink.Read.zeroFilled s.flags.val = true ∧ 2^31-1 < s.size.val
  rw [← e1]
  rcases tested h with ⟨yes,h⟩ | ⟨no,h⟩
  · peel h with i e2
    cases same h
    have i_ : i.val = 2^31-1 := by rw [← same e2]; decide
    rw [decide_eq_true_iff]
    show i.val < s.size.val ↔ _
    rw [i_]; simp [yes]
  · cases same h
    simp [no]

/-- A section that isn't left whole may be cut. -/
theorem whole_ok {d : List Std.U8} {s : MachoSection} (good : Orderly d s) {H : Held} {b} (h : offsets.is_whole s H.atoms = ok b) (cut_ : b = false) : Cuttable H (sectionOf d s) := by
  subst cut_
  unfold offsets.is_whole at h
  peel h with can e1
  rcases tested h with ⟨yes,h⟩ | ⟨_,h⟩
  swap
  · cases same h
  rw [yes] at e1
  have parts : s.flags.val % 256 ≠ 5 ∧ (sectionOf d s).segment ≠ "__LD" ∧ (sectionOf d s).name ≠ "__eh_frame" := by
    unfold offsets.can_split at e1
    rcases tested e1 with ⟨_,e1⟩ | ⟨_,e1⟩
    · cases same e1
    peel e1 with b1 n1
    rcases tested e1 with ⟨_,e1⟩ | ⟨no1,e1⟩
    · cases same e1
    peel e1 with b2 n2
    rcases tested e1 with ⟨_,e1⟩ | ⟨_,e1⟩
    · cases same e1
    peel e1 with b3 n3
    rcases tested e1 with ⟨_,e1⟩ | ⟨no3,e1⟩
    · cases same e1
    peel e1 with t n4
    rcases tested e1 with ⟨_,e1⟩ | ⟨no4,e1⟩
    · cases same e1
    refine ⟨fun e => no4 (UScalar.eq_of_val_eq ?_),mt (linker_ok good n1).mpr no1,mt (frames_ok good n3).mpr no3⟩
    rw [type_is n4,e]; unfold bald_macho_types.S_LITERAL_POINTERS; rfl
  refine ⟨parts.1,parts.2.1,parts.2.2,?_⟩
  rcases tested h with ⟨yes,h⟩ | ⟨_,h⟩
  · exact .inl yes
  peel h with b1 n1
  rcases tested h with ⟨yes,h⟩ | ⟨_,h⟩
  · exact .inr (.inl ((large_ok n1).mp yes))
  peel h with b2 n2
  rcases tested h with ⟨yes,h⟩ | ⟨_,h⟩
  · exact .inr (.inr ((literals_ok n2).mp yes))
  · cases same h

#print axioms objects_ok
#print axioms whole_ok

end MachoCut
